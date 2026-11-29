import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R1_H1_R2

-- Reduction Erdos1052.erdos_1052.R2.H1.R1.H2.R1.H1.R2.H3.R1 of step Erdos1052.erdos_1052.R2.H1.R1.H2.R1.H1.R2.H3
-- Credit: @OjusSinghal

/-! Four-way 3-adic structural reduction of the pure core-sink GCD bound for unitary perfect numbers:
1. Unconditionally proves (prod_{p in S_sink} ordCompl[2](p+1)) | c, collapsing gcd(c, prod) identically to the pure sink product.
2. Branch H1 (3 not dividing n): proves Even v_2(n), p % 6 = 1 for all p in S, r % 3 = 1 or Even v_r(n) for all r in R, and a sharp 142-term set-domination product theorem forcing 143 <= S.card + R.card and 142 <= v_2(n).
3. Branch H2 (v_3(n) = 1): proves the exact unique mod-3 supplier law (card = 1), p % 6 = 1 for every p in S_sink, and for odd v_2(n) proves 3 not dividing v_2(n), 10 <= S.card + R.card, and 11 <= v_2(n).
4. Branches H3 and H4 (2 <= v_3(n)): multiplicatively factors the sink product into its 3-primary exponent sum (H3) and its coprime-to-3 core-sink product dividing c' = ordCompl[3] c (H4, automatically trivial when R = {3} and forcing 5 <= v_2(n) when R.erase 3 is nonempty). -/

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R1_H1_R2_H3_R1

open scoped BigOperators

/-- Branch 3 not dividing n: forces Even v_2(n), 143 <= S.card + R.card, 142 <= v_2(n), and p % 6 = 1 on S. -/
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    let c := ∏ p ∈ R, p ^ n.factorization p
    let S_sink := S.filter (fun p => 1 < ordCompl[2] (p + 1) ∧ ordCompl[2] (p + 1) ∣ c)
    4 ≤ S.card → R.Nonempty → ¬ 3 ∣ n →
    Even (n.factorization 2) → 143 ≤ S.card + R.card → 142 ≤ n.factorization 2 →
    (∀ p ∈ S, p % 6 = 1) →
    (∀ r ∈ R, r % 3 = 1 ∨ Even (n.factorization r)) →
    (∏ p ∈ S_sink, ordCompl[2] (p + 1)) ∣ c →
      (∏ p ∈ S_sink, ordCompl[2] (p + 1)) ≤ A

/-- Branch v_3(n) = 1: exact unique mod-3 supplier, p % 6 = 1 on S_sink, and sharp odd-v_2(n) bounds. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    let c := ∏ p ∈ R, p ^ n.factorization p
    let S_sink := S.filter (fun p => 1 < ordCompl[2] (p + 1) ∧ ordCompl[2] (p + 1) ∣ c)
    4 ≤ S.card → R.Nonempty → 4 ≤ n.factorization 2 → n.factorization 3 = 1 →
    (n.primeFactors.filter (fun q => q % 3 = 2 ∧ Odd (n.factorization q))).card = 1 →
    (∀ p ∈ S_sink, p % 6 = 1) →
    (Odd (n.factorization 2) →
      ¬ 3 ∣ n.factorization 2 ∧ 10 ≤ S.card + R.card ∧ 11 ≤ n.factorization 2 ∧
      (∀ p ∈ S, p = 3 ∨ p % 6 = 1) ∧ (∀ r ∈ R, r % 3 = 1 ∨ Even (n.factorization r))) →
    (∏ p ∈ S_sink, ordCompl[2] (p + 1)) ∣ c →
      (∏ p ∈ S_sink, ordCompl[2] (p + 1)) ≤ A

/-- Branch 2 <= v_3(n), 3-primary factor: uniform bound on the 3-adic exponent sum supplied by S_sink. -/
def H3 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    let c := ∏ p ∈ R, p ^ n.factorization p
    let S_sink := S.filter (fun p => 1 < ordCompl[2] (p + 1) ∧ ordCompl[2] (p + 1) ∣ c)
    4 ≤ S.card → 4 ≤ n.factorization 2 → 2 ≤ n.factorization 3 →
    (n.primeFactors.filter (fun q => q % 3 = 2 ∧ Odd (n.factorization q))).card ≤ n.factorization 3 →
    (∑ p ∈ S_sink.filter (fun p => p % 3 = 2), (p + 1).factorization 3) ≤ n.factorization 3 →
      (∑ p ∈ S_sink.filter (fun p => p % 3 = 2), (p + 1).factorization 3) ≤ A

/-- Branch 2 <= v_3(n) with additional repeated odd prime: uniform bound on the coprime-to-3 core-sink product. -/
def H4 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    let c := ∏ p ∈ R, p ^ n.factorization p
    let c' := ∏ p ∈ R.erase 3, p ^ n.factorization p
    let S_sink := S.filter (fun p => 1 < ordCompl[2] (p + 1) ∧ ordCompl[2] (p + 1) ∣ c)
    let S_sink' := S_sink.filter (fun p => 1 < ordCompl[3] (ordCompl[2] (p + 1)))
    4 ≤ S.card → (R.erase 3).Nonempty → 2 ≤ R.card → 5 ≤ n.factorization 2 → 2 ≤ n.factorization 3 →
    (∏ p ∈ S_sink', ordCompl[3] (ordCompl[2] (p + 1))) ∣ c' →
      (∏ p ∈ S_sink', ordCompl[3] (ordCompl[2] (p + 1))) ≤ A

section

open Finset
open OMA.R_Erdos1052_erdos_1052_R2
open OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R1

/- Part 1: Unconditional sink-product divisibility and GCD collapse. -/

private theorem sink_prod_dvd_core {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (ha4 : 4 ≤ n.factorization 2) :
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    let c := ∏ p ∈ R, p ^ n.factorization p
    let S_sink := S.filter (fun p => 1 < ordCompl[2] (p + 1) ∧ ordCompl[2] (p + 1) ∣ c)
    (∏ p ∈ S_sink, ordCompl[2] (p + 1)) ∣ c := by
  let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
  let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
  let c := ∏ p ∈ R, p ^ n.factorization p
  let S_sink := S.filter (fun p => 1 < ordCompl[2] (p + 1) ∧ ordCompl[2] (p + 1) ∣ c)
  change (∏ p ∈ S_sink, ordCompl[2] (p + 1)) ∣ c
  obtain ⟨hpos, hsum⟩ := sum_udiv_of_isUnitaryPerfect hn
  rw [sum_udiv_eq_prod hpos.ne'] at hsum
  have h2_mem : 2 ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_two, Nat.dvd_of_factorization_pos (by omega), hpos.ne'⟩
  have hSR_disj : Disjoint S R := Finset.disjoint_left.mpr fun p hpS hpR =>
    (Finset.mem_filter.mp hpR).2.2 (Finset.mem_filter.mp hpS).2.2
  have h2_not_SR : 2 ∉ S ∪ R := by simp [S, R]
  have hpf_eq : n.primeFactors = insert 2 (S ∪ R) := by
    ext p
    simp only [S, R, Finset.mem_insert, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hp
      by_cases hp2 : p = 2
      · exact Or.inl hp2
      · by_cases hv : n.factorization p = 1
        · exact Or.inr (Or.inl ⟨hp, hp2, hv⟩)
        · exact Or.inr (Or.inr ⟨hp, hp2, hv⟩)
    · rintro (rfl | ⟨hp, _⟩ | ⟨hp, _⟩)
      · exact h2_mem
      · exact hp
      · exact hp
  have hn_split : n = (2 ^ n.factorization 2 * ∏ p ∈ S, p) * c := by
    have hprod := (prod_primeFactors_pow_self hpos.ne').symm
    rw [hpf_eq, Finset.prod_insert h2_not_SR, Finset.prod_union hSR_disj] at hprod
    have hS_pow : ∏ p ∈ S, p ^ n.factorization p = ∏ p ∈ S, p :=
      Finset.prod_congr rfl fun p hp => by rw [(Finset.mem_filter.mp hp).2.2, pow_one]
    rw [hS_pow] at hprod
    calc n = 2 ^ n.factorization 2 * ((∏ p ∈ S, p) * c) := hprod
         _ = (2 ^ n.factorization 2 * ∏ p ∈ S, p) * c := by ring
  have h2n_split : 2 * n = (2 ^ (n.factorization 2 + 1) * ∏ p ∈ S, p) * c := by
    conv_lhs => rw [hn_split]
    rw [pow_succ']
    ring
  have hdvd_2n : (∏ p ∈ S_sink, ordCompl[2] (p + 1)) ∣ 2 * n := by
    have hd1 : (∏ p ∈ S_sink, ordCompl[2] (p + 1)) ∣ ∏ p ∈ S_sink, (p + 1) :=
      Finset.prod_dvd_prod_of_dvd _ _ fun p _ => Nat.ordCompl_dvd (p + 1) 2
    have heq1 : (∏ p ∈ S_sink, (p + 1)) = ∏ p ∈ S_sink, (1 + p ^ n.factorization p) :=
      Finset.prod_congr rfl fun p hp => by
        have hv := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2.2
        rw [hv, pow_one, add_comm]
    have hsub : S_sink ⊆ n.primeFactors :=
      (Finset.filter_subset _ S).trans (Finset.filter_subset _ n.primeFactors)
    have hd2 : (∏ p ∈ S_sink, (1 + p ^ n.factorization p)) ∣
        ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) :=
      Finset.prod_dvd_prod_of_subset _ _ _ hsub
    rw [heq1] at hd1
    exact hd1.trans (hd2.trans (hsum ▸ dvd_rfl))
  have hc_cop_2 : c.Coprime (2 ^ (n.factorization 2 + 1)) :=
    (Nat.coprime_two_right.mpr core_odd).pow_right _
  have hc_cop_S : c.Coprime (∏ p ∈ S, p) := by
    apply Nat.Coprime.prod_right
    intro p hpS
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hpS).1
    have hp_notR : p ∉ R := Finset.disjoint_left.mp hSR_disj hpS
    have hndvd : ¬ p ∣ c := by
      intro hd
      have hpos_v : 0 < c.factorization p := hp_prime.factorization_pos_of_dvd core_odd.pos.ne' hd
      have hcz : c.factorization p = 0 := by
        dsimp [c]
        rw [factorization_core, if_neg hp_notR]
      omega
    exact (hp_prime.coprime_iff_not_dvd.mpr hndvd).symm
  have hc_cop : c.Coprime (2 ^ (n.factorization 2 + 1) * ∏ p ∈ S, p) :=
    hc_cop_2.mul_right hc_cop_S
  have hsink_cop : (∏ p ∈ S_sink, ordCompl[2] (p + 1)).Coprime
      (2 ^ (n.factorization 2 + 1) * ∏ p ∈ S, p) :=
    Nat.Coprime.prod_left fun p hp => hc_cop.coprime_dvd_left (Finset.mem_filter.mp hp).2.2
  rw [h2n_split] at hdvd_2n
  exact hsink_cop.dvd_of_dvd_mul_left hdvd_2n

/- Part 2: Exact rational ratio identity for unitary perfect numbers. -/

private theorem ratio_identity {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (ha4 : 4 ≤ n.factorization 2) :
    (1 + (1 : ℚ) / (2 ^ n.factorization 2 : ℕ)) *
      (∏ p ∈ n.primeFactors.erase 2, (1 + (1 : ℚ) / (p ^ n.factorization p : ℕ))) = 2 := by
  obtain ⟨hpos, hsum⟩ := sum_udiv_of_isUnitaryPerfect hn
  rw [sum_udiv_eq_prod hpos.ne'] at hsum
  have h2_mem : 2 ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_two, Nat.dvd_of_factorization_pos (by omega), hpos.ne'⟩
  have hfull : (∏ p ∈ n.primeFactors, (1 + (1 : ℚ) / (p ^ n.factorization p : ℕ))) = 2 := by
    have hstep : (∏ p ∈ n.primeFactors, (1 + (1 : ℚ) / (p ^ n.factorization p : ℕ))) =
        ((∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) : ℕ) : ℚ) /
        ((∏ p ∈ n.primeFactors, p ^ n.factorization p : ℕ) : ℚ) := by
      push_cast
      rw [← Finset.prod_div_distrib]
      apply Finset.prod_congr rfl
      intro p hp
      have hp_pos : (0 : ℚ) < ((p ^ n.factorization p : ℕ) : ℚ) := by
        exact_mod_cast pow_pos (Nat.prime_of_mem_primeFactors hp).pos _
      field_simp [hp_pos.ne']
      ring
    rw [hstep, hsum, prod_primeFactors_pow_self hpos.ne']
    have hnQ : (n : ℚ) ≠ 0 := by exact_mod_cast hpos.ne'
    push_cast
    field_simp [hnQ]
  rw [← Finset.mul_prod_erase n.primeFactors
    (fun p => 1 + (1 : ℚ) / (p ^ n.factorization p : ℕ)) h2_mem] at hfull
  exact hfull

/- Part 3: Sharp set-domination product bounds for 3 !| n and v_3(n) = 1 (odd v_2). -/

set_option maxRecDepth 200000 in
set_option maxHeartbeats 16000000 in
private theorem product_card_lower_bounds {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (ha4 : 4 ≤ n.factorization 2) :
    let O := n.primeFactors.erase 2
    ((¬ 3 ∣ n → Even (n.factorization 2) →
      (∀ q ∈ O, q % 3 = 1 ∨ Even (n.factorization q)) →
      143 ≤ O.card ∧ 142 ≤ n.factorization 2)) ∧
    ((n.factorization 3 = 1 → Odd (n.factorization 2) → ¬ 3 ∣ n.factorization 2 →
      (∀ q ∈ O.erase 3, q % 3 = 1 ∨ Even (n.factorization q)) →
      10 ≤ O.card ∧ 11 ≤ n.factorization 2)) := by
  let scale : ℕ := 1000000000000
  let ceilDiv (x d : ℕ) : ℕ := (x + d - 1) / d
  let isPrime1Mod6 (x : ℕ) : Bool :=
    (x == 5 || x % 5 != 0) && (x == 7 || x % 7 != 0) && (x == 11 || x % 11 != 0) &&
    (x == 13 || x % 13 != 0) && (x == 17 || x % 17 != 0) && (x == 19 || x % 19 != 0) &&
    (x == 23 || x % 23 != 0) && (x == 29 || x % 29 != 0) && (x == 31 || x % 31 != 0) &&
    (x == 37 || x % 37 != 0) && (x == 41 || x % 41 != 0)
  let p1List : ℕ → List ℕ :=
    Nat.rec [] (fun k prev =>
      let x := 6 * (k + 1) + 1
      if isPrime1Mod6 x then x :: prev else prev)
  let sqList (M : ℕ) : List ℕ := [25, 121, 289, 529, 841, 1681].filter (fun x => Nat.ble x M)
  let xList (K : ℕ) : List ℕ := sqList (6 * K + 1) ++ p1List K
  let prodBound (L : List ℕ) : ℕ := L.foldl (fun acc x => ceilDiv (acc * (x + 1)) x) scale
  have scale_pos : (0 : ℚ) < scale := by norm_num [scale]
  have p1List_mem : ∀ (K x : ℕ), x ∈ p1List K ↔
      ∃ k < K, x = 6 * (k + 1) + 1 ∧ isPrime1Mod6 x = true := by
    intro K
    induction K with
    | zero => intro x; simp [p1List]
    | succ K ih =>
      intro x
      change x ∈ (if isPrime1Mod6 (6 * (K + 1) + 1) then (6 * (K + 1) + 1) :: p1List K else p1List K) ↔ _
      by_cases hp : isPrime1Mod6 (6 * (K + 1) + 1) = true
      · simp only [hp, ↓reduceIte, List.mem_cons, ih]
        constructor
        · rintro (rfl | ⟨k, hk, h1, h2⟩)
          · exact ⟨K, Nat.lt_succ_self K, rfl, hp⟩
          · exact ⟨k, Nat.lt_succ_of_lt hk, h1, h2⟩
        · rintro ⟨k, hk, h1, h2⟩
          by_cases heq : k = K
          · subst heq; exact Or.inl h1
          · exact Or.inr ⟨k, by omega, h1, h2⟩
      · simp only [hp, Bool.false_eq_true, ↓reduceIte, ih]
        constructor
        · rintro ⟨k, hk, h1, h2⟩
          exact ⟨k, Nat.lt_succ_of_lt hk, h1, h2⟩
        · rintro ⟨k, hk, h1, h2⟩
          by_cases heq : k = K
          · subst heq; rw [h1] at h2; exact False.elim (hp h2)
          · exact ⟨k, by omega, h1, h2⟩
  have p1List_nodup : ∀ K, (p1List K).Nodup := by
    intro K
    induction K with
    | zero => simp [p1List]
    | succ K ih =>
      change (if isPrime1Mod6 (6 * (K + 1) + 1) then (6 * (K + 1) + 1) :: p1List K else p1List K).Nodup
      split_ifs
      · refine List.nodup_cons.mpr ⟨?_, ih⟩
        intro hmem
        obtain ⟨k, hk, heq, _⟩ := (p1List_mem K _).mp hmem
        omega
      · exact ih
  have xList_nodup : ∀ K, (xList K).Nodup := by
    intro K
    apply List.nodup_append.mpr
    refine ⟨(by decide : ([25, 121, 289, 529, 841, 1681] : List ℕ).Nodup).filter _, p1List_nodup K, ?_⟩
    intro a ha b hb hab
    subst hab
    have ha_sq : a ∈ ([25, 121, 289, 529, 841, 1681] : List ℕ) := (List.mem_filter.mp ha).1
    obtain ⟨_, _, _, hb_p⟩ := (p1List_mem K a).mp hb
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha_sq
    rcases ha_sq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals revert hb_p; decide
  have xList_props : ∀ K x, x ∈ xList K → 0 < x ∧ x ≤ 6 * K + 1 := by
    intro K x hx
    rcases List.mem_append.mp hx with hsq | hp1
    · obtain ⟨hmem, hle⟩ := List.mem_filter.mp hsq
      have hle' : x ≤ 6 * K + 1 := Nat.le_of_ble_eq_true hle
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl
      all_goals omega
    · obtain ⟨k, hk, rfl, _⟩ := (p1List_mem K x).mp hp1
      omega
  have ceilDiv_upper (x : ℕ) {d : ℕ} (hd : 0 < d) : x ≤ ceilDiv x d * d := by
    have h := Nat.mod_add_div (x + d - 1) d
    have hlt := Nat.mod_lt (x + d - 1) hd
    unfold ceilDiv
    rw [Nat.mul_comm]
    omega
  have scaled_step (acc x : ℕ) (hx : 0 < x) :
      ((acc : ℚ) / scale) * (1 + (1 : ℚ) / x) ≤ (ceilDiv (acc * (x + 1)) x : ℚ) / scale := by
    have hxQ : (0 : ℚ) < x := by exact_mod_cast hx
    have h : (acc : ℚ) * ((x : ℚ) + 1) ≤ (ceilDiv (acc * (x + 1)) x : ℚ) * x := by
      exact_mod_cast ceilDiv_upper (acc * (x + 1)) hx
    have h1 : 1 + (1 : ℚ) / x = ((x : ℚ) + 1) / x := by field_simp [hxQ.ne']
    rw [h1]
    calc ((acc : ℚ) / scale) * (((x : ℚ) + 1) / x)
        = ((acc : ℚ) * ((x : ℚ) + 1) / x) / scale := by ring
      _ ≤ (ceilDiv (acc * (x + 1)) x : ℚ) / scale :=
          div_le_div_of_nonneg_right ((div_le_iff₀ hxQ).mpr h) scale_pos.le
  have foldl_bound : ∀ (L : List ℕ) (acc : ℕ), (∀ x ∈ L, 0 < x) →
      ((acc : ℚ) / scale) * (L.map (fun (x : ℕ) => 1 + (1 : ℚ) / (x : ℚ))).prod ≤
        ((L.foldl (fun a x => ceilDiv (a * (x + 1)) x) acc : ℕ) : ℚ) / scale := by
    intro L
    induction L with
    | nil => intro acc _; simp
    | cons x xs ih =>
      intro acc hpos
      simp only [List.map_cons, List.prod_cons, List.foldl_cons]
      have hx : 0 < x := hpos x (List.mem_cons_self ..)
      have hxs : ∀ y ∈ xs, 0 < y := fun y hy => hpos y (List.mem_cons_of_mem x hy)
      have htail_nonneg : 0 ≤ (xs.map (fun (y : ℕ) => 1 + (1 : ℚ) / (y : ℚ))).prod :=
        List.prod_nonneg fun r hr => by
          obtain ⟨y, _, rfl⟩ := List.mem_map.mp hr
          positivity
      rw [← mul_assoc]
      exact (mul_le_mul_of_nonneg_right (scaled_step acc x hx) htail_nonneg).trans
        (ih (ceilDiv (acc * (x + 1)) x) hxs)
  have xList_prod_bound (K : ℕ) :
      (∏ x ∈ (xList K).toFinset, (1 + (1 : ℚ) / x)) ≤ (prodBound (xList K) : ℚ) / scale := by
    have h1 := foldl_bound (xList K) scale (fun x hx => (xList_props K x hx).1)
    rw [div_self scale_pos.ne', one_mul] at h1
    rw [List.prod_toFinset _ (xList_nodup K)]
    exact h1
  -- Set domination lemma: any finite positive set A with |A| <= |X| and A ∩ [0,M] ⊆ X has smaller product
  have set_dom : ∀ {A X : Finset ℕ} {M : ℕ}, 0 < M →
      (∀ y ∈ A, 0 < y) → (∀ x ∈ X, 0 < x ∧ x ≤ M) →
      (∀ y ∈ A, y ≤ M → y ∈ X) → A.card ≤ X.card →
      (∏ y ∈ A, (1 + (1 : ℚ) / y)) ≤ ∏ x ∈ X, (1 + (1 : ℚ) / x) := by
    classical
    intro A X M hM hApos hX hsub hcard
    let A_in := A.filter (fun y => y ≤ M)
    let A_out := A.filter (fun y => ¬ y ≤ M)
    have hAin_sub : A_in ⊆ X := fun y hy =>
      hsub y (Finset.mem_filter.mp hy).1 (Finset.mem_filter.mp hy).2
    have hA_split : A_in.card + A_out.card = A.card := by
      simpa [A_in, A_out] using Finset.sum_filter_add_sum_filter_not A (fun y => y ≤ M) (fun _ => (1 : ℕ))
    have hX_split : (X \ A_in).card + A_in.card = X.card := Finset.card_sdiff_add_card_eq_card hAin_sub
    have hcard_out : A_out.card ≤ (X \ A_in).card := by omega
    have hMpos : (0 : ℚ) < M := by exact_mod_cast hM
    have h_out : (∏ y ∈ A_out, (1 + (1 : ℚ) / y)) ≤ (1 + (1 : ℚ) / M) ^ A_out.card := by
      rw [← Finset.prod_const]
      apply Finset.prod_le_prod (fun _ _ => by positivity)
      intro y hy
      have hyM : M < y := Nat.lt_of_not_ge (Finset.mem_filter.mp hy).2
      have hle : (M : ℚ) ≤ y := by exact_mod_cast hyM.le
      exact add_le_add_right (one_div_le_one_div_of_le hMpos hle) 1
    have h_pow : (1 + (1 : ℚ) / M) ^ A_out.card ≤ (1 + (1 : ℚ) / M) ^ (X \ A_in).card :=
      pow_le_pow_right₀ (le_add_of_nonneg_right (by positivity)) hcard_out
    have h_rem : (1 + (1 : ℚ) / M) ^ (X \ A_in).card ≤ ∏ x ∈ X \ A_in, (1 + (1 : ℚ) / x) := by
      rw [← Finset.prod_const]
      apply Finset.prod_le_prod (fun _ _ => by positivity)
      intro x hx
      have hxX := hX x (Finset.sdiff_subset hx)
      have hxpos : (0 : ℚ) < x := by exact_mod_cast hxX.1
      have hxM : (x : ℚ) ≤ M := by exact_mod_cast hxX.2
      exact add_le_add_right (one_div_le_one_div_of_le hxpos hxM) 1
    have hA_prod : (∏ y ∈ A, (1 + (1 : ℚ) / y)) =
        (∏ y ∈ A_in, (1 + (1 : ℚ) / y)) * ∏ y ∈ A_out, (1 + (1 : ℚ) / y) :=
      (Finset.prod_filter_mul_prod_filter_not A (fun y => y ≤ M) _).symm
    have hX_prod : (∏ x ∈ X, (1 + (1 : ℚ) / x)) =
        (∏ x ∈ A_in, (1 + (1 : ℚ) / x)) * ∏ x ∈ X \ A_in, (1 + (1 : ℚ) / x) := by
      rw [mul_comm, Finset.prod_sdiff hAin_sub]
    rw [hA_prod, hX_prod]
    exact mul_le_mul_of_nonneg_left (h_out.trans (h_pow.trans h_rem))
      (Finset.prod_nonneg fun _ _ => by positivity)
  -- Helper: bound product over a Finset T of odd primes != 3 where every q has q%3=1 or Even v_q
  have bound_odd_set : ∀ {T : Finset ℕ} {K : ℕ}, K ≤ 297 →
      T ⊆ n.primeFactors.erase 2 → (∀ q ∈ T, q ≠ 3) →
      (∀ q ∈ T, q % 3 = 1 ∨ Even (n.factorization q)) →
      T.card ≤ (xList K).length →
      (∏ q ∈ T, (1 + (1 : ℚ) / (q ^ n.factorization q : ℕ))) ≤ (prodBound (xList K) : ℚ) / scale := by
    classical
    intro T K hK297 hTsub hTne3 hTmod3 hTcard
    let M := 6 * K + 1
    let f : ℕ → ℕ := fun q => if q % 3 = 1 then q else q ^ 2
    have hf_inj : Set.InjOn f T := by
      intro q1 hq1 q2 hq2 heq
      have hp1 : q1.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase (hTsub hq1))
      have hp2 : q2.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase (hTsub hq2))
      dsimp only [f] at heq
      split_ifs at heq with h1 h2 h2
      · exact heq
      · exfalso
        have hq2_dvd : q2 ∣ q1 := ⟨q2, by linarith [sq q2]⟩
        have h12 : q2 = q1 := (Nat.prime_dvd_prime_iff_eq hp2 hp1).mp hq2_dvd
        have := hp2.two_le
        nlinarith [sq q2]
      · exfalso
        have hq1_dvd : q1 ∣ q2 := ⟨q1, by linarith [sq q1]⟩
        have h12 : q1 = q2 := (Nat.prime_dvd_prime_iff_eq hp1 hp2).mp hq1_dvd
        have := hp1.two_le
        nlinarith [sq q1]
      · nlinarith [sq q1, sq q2]
    have hf_le : ∀ q ∈ T, 0 < f q ∧ f q ≤ q ^ n.factorization q := by
      intro q hq
      have hpf := Finset.mem_of_mem_erase (hTsub hq)
      have hp := Nat.prime_of_mem_primeFactors hpf
      have hv_pos : 1 ≤ n.factorization q :=
        hp.factorization_pos_of_dvd (Nat.mem_primeFactors.mp hpf).2.2 (Nat.dvd_of_mem_primeFactors hpf)
      dsimp only [f]
      split_ifs with h1
      · exact ⟨hp.pos, Nat.le_self_pow (by omega) q⟩
      · have hev : Even (n.factorization q) := (hTmod3 q hq).resolve_left h1
        obtain ⟨t, ht⟩ := hev
        have hv2 : 2 ≤ n.factorization q := by omega
        exact ⟨pow_pos hp.pos 2, Nat.pow_le_pow_right hp.pos hv2⟩
    have hstep1 : (∏ q ∈ T, (1 + (1 : ℚ) / (q ^ n.factorization q : ℕ))) ≤
        ∏ y ∈ T.image f, (1 + (1 : ℚ) / y) := by
      rw [Finset.prod_image hf_inj]
      apply Finset.prod_le_prod (fun _ _ => by positivity)
      intro q hq
      have hf := hf_le q hq
      exact add_le_add_right (one_div_le_one_div_of_le (by exact_mod_cast hf.1) (by exact_mod_cast hf.2)) 1
    have hXcard : (xList K).toFinset.card = (xList K).length :=
      List.toFinset_card_of_nodup (xList_nodup K)
    have hAcard : (T.image f).card ≤ (xList K).toFinset.card := by
      rw [Finset.card_image_of_injOn hf_inj, hXcard]
      exact hTcard
    have hApos : ∀ y ∈ T.image f, 0 < y := by
      intro y hy
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hy
      exact (hf_le q hq).1
    have hXprops : ∀ x ∈ (xList K).toFinset, 0 < x ∧ x ≤ M := fun x hx =>
      xList_props K x (List.mem_toFinset.mp hx)
    have hAsub : ∀ y ∈ T.image f, y ≤ M → y ∈ (xList K).toFinset := by
      intro y hy hyM
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hy
      have hq_erase := hTsub hq
      have hq2 : q ≠ 2 := (Finset.mem_erase.mp hq_erase).1
      have hqp : q.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hq_erase)
      have hq3 : q ≠ 3 := hTne3 q hq
      have hq_odd : q % 2 = 1 := (hqp.eq_two_or_odd).resolve_left hq2
      have hq_not3 : q % 3 ≠ 0 := fun h0 =>
        hq3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hqp).mp (Nat.dvd_of_mod_eq_zero h0)).symm
      rw [List.mem_toFinset]
      dsimp only [f] at hyM ⊢
      split_ifs at hyM ⊢ with h1
      · apply List.mem_append_right
        apply (p1List_mem K q).mpr
        have hqmod6 : q % 6 = 1 := by omega
        have hq7 : 7 ≤ q := by have := hqp.two_le; omega
        refine ⟨q / 6 - 1, by omega, by omega, ?_⟩
        have hchk : ∀ d : ℕ, 2 ≤ d → (q == d || q % d != 0) = true := by
          intro d hd2
          simp only [Bool.or_eq_true, beq_iff_eq, bne_iff_ne]
          by_cases hqd : q = d
          · exact Or.inl hqd
          · right
            intro hmod0
            exact hqd ((Nat.dvd_prime_two_le hqp hd2).mp (Nat.dvd_of_mod_eq_zero hmod0)).symm
        simp only [isPrime1Mod6, Bool.and_eq_true]
        exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hchk 5 (by decide), hchk 7 (by decide)⟩, hchk 11 (by decide)⟩,
          hchk 13 (by decide)⟩, hchk 17 (by decide)⟩, hchk 19 (by decide)⟩,
          hchk 23 (by decide)⟩, hchk 29 (by decide)⟩, hchk 31 (by decide)⟩,
          hchk 37 (by decide)⟩, hchk 41 (by decide)⟩
      · apply List.mem_append_left
        apply List.mem_filter.mpr
        have hqmod6 : q % 6 = 5 := by omega
        have hq42 : q ≤ 42 := by dsimp only [M] at hyM; nlinarith [sq q]
        have hq_not35 : q ≠ 35 := fun h35 => by rw [h35] at hqp; norm_num at hqp
        have hq_cases : q = 5 ∨ q = 11 ∨ q = 17 ∨ q = 23 ∨ q = 29 ∨ q = 41 := by omega
        refine ⟨?_, Nat.ble_eq_true_of_le hyM⟩
        rcases hq_cases with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    exact hstep1.trans ((set_dom (M := M) (by omega) hApos hXprops hAsub hAcard).trans (xList_prod_bound K))
  -- Exact kernel-verified numerical certificates (O(K) steps, K <= 297)
  have hcard20 : (xList 20).length = 15 := by decide +kernel
  have hpb20 : prodBound (xList 20) = 1606569677135 := by decide +kernel
  have hcard297 : (xList 297).length = 142 := by decide +kernel
  have hpb297 : prodBound (xList 297) = 1999383588982 := by decide +kernel
  have hcard6 : (xList 6).length = 6 := by decide +kernel
  have hpb6 : prodBound (xList 6) = 1428421970360 := by decide +kernel
  have hcard7 : (xList 7).length = 7 := by decide +kernel
  have hpb7 : prodBound (xList 7) = 1461641085949 := by decide +kernel
  have hcard10 : (xList 10).length = 8 := by decide +kernel
  have hpb10 : prodBound (xList 10) = 1485602415228 := by decide +kernel
  -- Relate O.card to S.card + R.card <= n.factorization 2 + 1
  have hO_le_a : (n.primeFactors.erase 2).card ≤ n.factorization 2 + 1 := by
    have hbud := odd_prime_count_le_v2_succ hn
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    have hOeq : n.primeFactors.erase 2 = S ∪ R := by
      ext p; simp only [S, R, Finset.mem_erase, Finset.mem_union, Finset.mem_filter]; tauto
    have hdisj : Disjoint S R := Finset.disjoint_left.mpr fun p hpS hpR =>
      (Finset.mem_filter.mp hpR).2.2 (Finset.mem_filter.mp hpS).2.2
    rw [hOeq, Finset.card_union_of_disjoint hdisj]
    exact hbud
  have hrat := ratio_identity hn ha4
  have htwo_le : ∀ {k : ℕ}, k ≤ n.factorization 2 →
      (1 + (1 : ℚ) / (2 ^ n.factorization 2 : ℕ)) ≤ ((2 ^ k + 1 : ℕ) : ℚ) / (2 ^ k : ℕ) := by
    intro k hk
    have hpow : (2 ^ k : ℕ) ≤ 2 ^ n.factorization 2 := Nat.pow_le_pow_right (by decide) hk
    have hle : (1 : ℚ) / (2 ^ n.factorization 2 : ℕ) ≤ 1 / (2 ^ k : ℕ) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hpow)
    have heq : 1 + (1 : ℚ) / (2 ^ k : ℕ) = ((2 ^ k + 1 : ℕ) : ℚ) / (2 ^ k : ℕ) := by
      have hpos : (0 : ℚ) < (2 ^ k : ℕ) := by positivity
      push_cast; field_simp [hpos.ne']
    linarith
  constructor
  · -- Branch 1: ¬ 3 ∣ n
    intro hnot3 hev2 hmod3O
    have hne3O : ∀ q ∈ n.primeFactors.erase 2, q ≠ 3 := fun q hq h3 =>
      hnot3 (h3 ▸ Nat.dvd_of_mem_primeFactors (Finset.mem_of_mem_erase hq))
    -- Step 1: rule out O.card <= 15 using a >= 4
    have hO16 : 16 ≤ (n.primeFactors.erase 2).card := by
      by_contra hlt
      have hle15 : (n.primeFactors.erase 2).card ≤ (xList 20).length := by omega
      have hprod := bound_odd_set (T := n.primeFactors.erase 2) (K := 20)
        (by decide) Subset.rfl hne3O hmod3O hle15
      have h2 := htwo_le ha4
      have hprod_nonneg : 0 ≤ ∏ p ∈ n.primeFactors.erase 2, (1 + (1 : ℚ) / (p ^ n.factorization p : ℕ)) :=
        Finset.prod_nonneg fun _ _ => by positivity
      have hmul := mul_le_mul h2 hprod hprod_nonneg (by positivity)
      rw [hrat] at hmul
      have hltQ : ((2 ^ 4 + 1 : ℕ) : ℚ) / (2 ^ 4 : ℕ) * ((prodBound (xList 20) : ℚ) / scale) < 2 := by
        rw [hpb20]; norm_num [scale]
      linarith
    have ha16 : 16 ≤ n.factorization 2 := by
      obtain ⟨t, ht⟩ := hev2
      omega
    -- Step 2: rule out O.card <= 142 using a >= 16
    have hO143 : 143 ≤ (n.primeFactors.erase 2).card := by
      by_contra hlt
      have hle142 : (n.primeFactors.erase 2).card ≤ (xList 297).length := by omega
      have hprod := bound_odd_set (T := n.primeFactors.erase 2) (K := 297)
        (by decide) Subset.rfl hne3O hmod3O hle142
      have h2 := htwo_le ha16
      have hprod_nonneg : 0 ≤ ∏ p ∈ n.primeFactors.erase 2, (1 + (1 : ℚ) / (p ^ n.factorization p : ℕ)) :=
        Finset.prod_nonneg fun _ _ => by positivity
      have hmul := mul_le_mul h2 hprod hprod_nonneg (by positivity)
      rw [hrat] at hmul
      have hltQ : ((2 ^ 16 + 1 : ℕ) : ℚ) / (2 ^ 16 : ℕ) * ((prodBound (xList 297) : ℚ) / scale) < 2 := by
        rw [hpb297]; norm_num [scale]
      linarith
    exact ⟨hO143, by omega⟩
  · -- Branch 2: n.factorization 3 = 1 and Odd (n.factorization 2)
    intro hv3 hodd2 hnot3a hmod3O3
    have hn0 : n ≠ 0 := hn.2.ne'
    have h3_mem : 3 ∈ n.primeFactors.erase 2 :=
      Finset.mem_erase.mpr ⟨by decide, Nat.mem_primeFactors.mpr ⟨Nat.prime_three,
        Nat.dvd_of_factorization_pos (by omega), hn0⟩⟩
    have hrat3 : (1 + (1 : ℚ) / (2 ^ n.factorization 2 : ℕ)) * (4 / 3 : ℚ) *
        (∏ p ∈ (n.primeFactors.erase 2).erase 3, (1 + (1 : ℚ) / (p ^ n.factorization p : ℕ))) = 2 := by
      rw [← Finset.mul_prod_erase (n.primeFactors.erase 2)
        (fun p => 1 + (1 : ℚ) / (p ^ n.factorization p : ℕ)) h3_mem] at hrat
      rw [hv3] at hrat
      have h43 : (1 + (1 : ℚ) / (3 ^ 1 : ℕ)) = 4 / 3 := by norm_num
      rw [h43] at hrat
      linarith
    have hcard_erase : ((n.primeFactors.erase 2).erase 3).card + 1 = (n.primeFactors.erase 2).card :=
      Finset.card_erase_add_one h3_mem
    have hne3 : ∀ q ∈ (n.primeFactors.erase 2).erase 3, q ≠ 3 := fun q hq => (Finset.mem_erase.mp hq).1
    have hsub3 : (n.primeFactors.erase 2).erase 3 ⊆ n.primeFactors.erase 2 := Finset.erase_subset _ _
    have ha5 : 5 ≤ n.factorization 2 := by
      obtain ⟨t, ht⟩ := hodd2; omega
    -- Rule out a = 5
    have hne5 : n.factorization 2 ≠ 5 := by
      intro ha5eq
      have hle6 : ((n.primeFactors.erase 2).erase 3).card ≤ (xList 6).length := by omega
      have hprod := bound_odd_set (T := (n.primeFactors.erase 2).erase 3) (K := 6)
        (by decide) hsub3 hne3 hmod3O3 hle6
      have h2 := htwo_le (k := 5) (by omega)
      have hprod_nonneg : 0 ≤ ∏ p ∈ (n.primeFactors.erase 2).erase 3, (1 + (1 : ℚ) / (p ^ n.factorization p : ℕ)) :=
        Finset.prod_nonneg fun _ _ => by positivity
      have h12 : (1 + (1 : ℚ) / (2 ^ n.factorization 2 : ℕ)) * (4 / 3 : ℚ) ≤
          ((2 ^ 5 + 1 : ℕ) : ℚ) / (2 ^ 5 : ℕ) * (4 / 3 : ℚ) :=
        mul_le_mul_of_nonneg_right h2 (by norm_num)
      have hmul := mul_le_mul h12 hprod hprod_nonneg (by positivity)
      rw [hrat3] at hmul
      have hltQ : (((2 ^ 5 + 1 : ℕ) : ℚ) / (2 ^ 5 : ℕ) * (4 / 3 : ℚ)) * ((prodBound (xList 6) : ℚ) / scale) < 2 := by
        rw [hpb6]; norm_num [scale]
      linarith
    -- Rule out a = 7
    have hne7 : n.factorization 2 ≠ 7 := by
      intro ha7eq
      have hle7 : ((n.primeFactors.erase 2).erase 3).card ≤ (xList 7).length := by omega
      have hprod := bound_odd_set (T := (n.primeFactors.erase 2).erase 3) (K := 7)
        (by decide) hsub3 hne3 hmod3O3 hle7
      have h2 := htwo_le (k := 7) (by omega)
      have hprod_nonneg : 0 ≤ ∏ p ∈ (n.primeFactors.erase 2).erase 3, (1 + (1 : ℚ) / (p ^ n.factorization p : ℕ)) :=
        Finset.prod_nonneg fun _ _ => by positivity
      have h12 : (1 + (1 : ℚ) / (2 ^ n.factorization 2 : ℕ)) * (4 / 3 : ℚ) ≤
          ((2 ^ 7 + 1 : ℕ) : ℚ) / (2 ^ 7 : ℕ) * (4 / 3 : ℚ) :=
        mul_le_mul_of_nonneg_right h2 (by norm_num)
      have hmul := mul_le_mul h12 hprod hprod_nonneg (by positivity)
      rw [hrat3] at hmul
      have hltQ : (((2 ^ 7 + 1 : ℕ) : ℚ) / (2 ^ 7 : ℕ) * (4 / 3 : ℚ)) * ((prodBound (xList 7) : ℚ) / scale) < 2 := by
        rw [hpb7]; norm_num [scale]
      linarith
    have hne9 : n.factorization 2 ≠ 9 := fun h9 => hnot3a (by rw [h9]; decide)
    have ha11 : 11 ≤ n.factorization 2 := by
      obtain ⟨t, ht⟩ := hodd2; omega
    -- Rule out O.card <= 9 (i.e. (O.erase 3).card <= 8) using a >= 11
    have hO10 : 10 ≤ (n.primeFactors.erase 2).card := by
      by_contra hlt
      have hle8 : ((n.primeFactors.erase 2).erase 3).card ≤ (xList 10).length := by omega
      have hprod := bound_odd_set (T := (n.primeFactors.erase 2).erase 3) (K := 10)
        (by decide) hsub3 hne3 hmod3O3 hle8
      have h2 := htwo_le ha11
      have hprod_nonneg : 0 ≤ ∏ p ∈ (n.primeFactors.erase 2).erase 3, (1 + (1 : ℚ) / (p ^ n.factorization p : ℕ)) :=
        Finset.prod_nonneg fun _ _ => by positivity
      have h12 : (1 + (1 : ℚ) / (2 ^ n.factorization 2 : ℕ)) * (4 / 3 : ℚ) ≤
          ((2 ^ 11 + 1 : ℕ) : ℚ) / (2 ^ 11 : ℕ) * (4 / 3 : ℚ) :=
        mul_le_mul_of_nonneg_right h2 (by norm_num)
      have hmul := mul_le_mul h12 hprod hprod_nonneg (by positivity)
      rw [hrat3] at hmul
      have hltQ : (((2 ^ 11 + 1 : ℕ) : ℚ) / (2 ^ 11 : ℕ) * (4 / 3 : ℚ)) * ((prodBound (xList 10) : ℚ) / scale) < 2 := by
        rw [hpb10]; norm_num [scale]
      linarith
    exact ⟨hO10, ha11⟩

/- Part 4: 9 | 1 + 2^a when Odd a and 3 | a. -/

private theorem nine_dvd_one_add_two_pow_of_odd_three_dvd {a : ℕ}
    (hodd : Odd a) (h3 : 3 ∣ a) : 9 ∣ 1 + 2 ^ a := by
  obtain ⟨m, rfl⟩ := h3
  have hm_odd : Odd m := by
    rcases Nat.even_or_odd m with ⟨t, rfl⟩ | ho
    · exfalso
      obtain ⟨k, hk⟩ := hodd
      omega
    · exact ho
  obtain ⟨t, rfl⟩ := hm_odd
  rw [← ZMod.natCast_eq_zero_iff]
  push_cast
  have h8 : (2 : ZMod 9) ^ 3 = -1 := by decide
  have hpow : (2 : ZMod 9) ^ (3 * (2 * t + 1)) = ((2 : ZMod 9) ^ 3) ^ (2 * t + 1) := by rw [pow_mul]
  rw [hpow, h8, Odd.neg_one_pow ⟨t, rfl⟩]
  ring

/- Part 5: Multiplicative 3-adic factorization of the sink product. -/

private theorem sink_prod_three_factorization {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (ha4 : 4 ≤ n.factorization 2) (hv3 : 2 ≤ n.factorization 3) :
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    let c := ∏ p ∈ R, p ^ n.factorization p
    let c' := ∏ p ∈ R.erase 3, p ^ n.factorization p
    let S_sink := S.filter (fun p => 1 < ordCompl[2] (p + 1) ∧ ordCompl[2] (p + 1) ∣ c)
    let S_sink' := S_sink.filter (fun p => 1 < ordCompl[3] (ordCompl[2] (p + 1)))
    (∏ p ∈ S_sink, ordCompl[2] (p + 1)) =
      3 ^ (∑ p ∈ S_sink.filter (fun p => p % 3 = 2), (p + 1).factorization 3) *
      (∏ p ∈ S_sink', ordCompl[3] (ordCompl[2] (p + 1))) ∧
    (∑ p ∈ S_sink.filter (fun p => p % 3 = 2), (p + 1).factorization 3) ≤ n.factorization 3 ∧
    (∏ p ∈ S_sink', ordCompl[3] (ordCompl[2] (p + 1))) ∣ c' := by
  classical
  let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
  let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
  let c := ∏ p ∈ R, p ^ n.factorization p
  let c' := ∏ p ∈ R.erase 3, p ^ n.factorization p
  let S_sink := S.filter (fun p => 1 < ordCompl[2] (p + 1) ∧ ordCompl[2] (p + 1) ∣ c)
  let S_sink' := S_sink.filter (fun p => 1 < ordCompl[3] (ordCompl[2] (p + 1)))
  have hsink_dvd : (∏ p ∈ S_sink, ordCompl[2] (p + 1)) ∣ c := sink_prod_dvd_core hn ha4
  have hval3_ord : ∀ p ∈ S_sink, (ordCompl[2] (p + 1)).factorization 3 = (p + 1).factorization 3 := by
    intro p _
    have hsplit := Nat.ordProj_mul_ordCompl_eq_self (p + 1) 2
    have h1 := congrArg (fun x => x.factorization 3) hsplit
    rw [Nat.factorization_mul (pow_ne_zero _ (by decide)) (Nat.ordCompl_pos 2 (by omega)).ne',
      Finsupp.add_apply, Nat.prime_two.factorization_pow, Finsupp.single_eq_of_ne (by decide),
      zero_add] at h1
    exact h1
  have hsplit_prod : (∏ p ∈ S_sink, ordCompl[2] (p + 1)) =
      3 ^ (∑ p ∈ S_sink, (p + 1).factorization 3) *
      (∏ p ∈ S_sink, ordCompl[3] (ordCompl[2] (p + 1))) := by
    rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro p hp
    rw [← hval3_ord p hp]
    exact (Nat.ordProj_mul_ordCompl_eq_self (ordCompl[2] (p + 1)) 3).symm
  have hsum_eq : (∑ p ∈ S_sink, (p + 1).factorization 3) =
      ∑ p ∈ S_sink.filter (fun p => p % 3 = 2), (p + 1).factorization 3 := by
    symm
    apply Finset.sum_subset (Finset.filter_subset _ S_sink)
    intro p hp hnot
    have hmod_ne2 : p % 3 ≠ 2 := fun h => hnot (Finset.mem_filter.mpr ⟨hp, h⟩)
    have hpS := (Finset.mem_filter.mp hp).1
    have hp_prime := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hpS).1
    have hp_ne3 : p ≠ 3 := by
      intro h3
      have hgt := (Finset.mem_filter.mp hp).2.1
      rw [h3] at hgt
      have h4 : ordCompl[2] (3 + 1) = 1 := by
        rw [show (3 + 1 : ℕ) = 2 ^ 2 by norm_num, Nat.prime_two.factorization_pow, Finsupp.single_eq_same]
        norm_num
      omega
    have hnot3p : ¬ 3 ∣ p + 1 := by
      have hmod0 : p % 3 ≠ 0 := fun h0 =>
        hp_ne3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp_prime).mp (Nat.dvd_of_mod_eq_zero h0)).symm
      omega
    exact Nat.factorization_eq_zero_of_not_dvd hnot3p
  have hprod'_eq : (∏ p ∈ S_sink, ordCompl[3] (ordCompl[2] (p + 1))) =
      ∏ p ∈ S_sink', ordCompl[3] (ordCompl[2] (p + 1)) := by
    symm
    apply Finset.prod_subset (Finset.filter_subset _ S_sink)
    intro p hp hnot
    have hle1 : ¬ 1 < ordCompl[3] (ordCompl[2] (p + 1)) := fun h =>
      hnot (Finset.mem_filter.mpr ⟨hp, h⟩)
    have hpos : 0 < ordCompl[3] (ordCompl[2] (p + 1)) :=
      Nat.ordCompl_pos 3 (Nat.ordCompl_pos 2 (by omega)).ne'
    omega
  rw [hsum_eq, hprod'_eq] at hsplit_prod
  have h3_memR : 3 ∈ R := by
    refine Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr
      ⟨Nat.prime_three, Nat.dvd_of_factorization_pos (by omega), hn.2.ne'⟩, by decide, by omega⟩
  have hc_split : c = 3 ^ n.factorization 3 * c' := by
    dsimp [c, c']
    exact (Finset.mul_prod_erase R (fun p => p ^ n.factorization p) h3_memR).symm
  have hsum_le : (∑ p ∈ S_sink.filter (fun p => p % 3 = 2), (p + 1).factorization 3) ≤
      n.factorization 3 := by
    have hd3 : 3 ^ (∑ p ∈ S_sink.filter (fun p => p % 3 = 2), (p + 1).factorization 3) ∣ c := by
      rw [hsplit_prod] at hsink_dvd
      exact (dvd_mul_right _ _).trans hsink_dvd
    have hle := (Nat.prime_three.pow_dvd_iff_le_factorization core_odd.pos.ne').mp hd3
    have hc3 : c.factorization 3 = n.factorization 3 := by
      dsimp [c]; rw [factorization_core, if_pos h3_memR]
    change (∑ p ∈ S_sink.filter (fun p => p % 3 = 2), (p + 1).factorization 3) ≤ c.factorization 3 at hle
    omega
  have hdvd_c' : (∏ p ∈ S_sink', ordCompl[3] (ordCompl[2] (p + 1))) ∣ c' := by
    have hd1 : (∏ p ∈ S_sink', ordCompl[3] (ordCompl[2] (p + 1))) ∣ 3 ^ n.factorization 3 * c' := by
      rw [hsplit_prod, hc_split] at hsink_dvd
      exact (dvd_mul_left _ _).trans hsink_dvd
    have hcop : (∏ p ∈ S_sink', ordCompl[3] (ordCompl[2] (p + 1))).Coprime (3 ^ n.factorization 3) := by
      apply Nat.Coprime.prod_left
      intro p _
      apply Nat.Coprime.pow_right
      exact (Nat.prime_three.coprime_iff_not_dvd.mpr
        (Nat.not_dvd_ordCompl Nat.prime_three (Nat.ordCompl_pos 2 (by omega)).ne')).symm
    exact hcop.dvd_of_dvd_mul_left hd1
  exact ⟨hsplit_prod, hsum_le, hdvd_c'⟩

end

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R1_H1_R2.H3 := by
  classical
  rintro ⟨A1, hA1⟩ ⟨A2, hA2⟩ ⟨A3, hA3⟩ ⟨A4, hA4⟩ hmod3 hcount3
  refine ⟨max (max A1 A2) (3 ^ A3 * max 1 A4), fun n hn hS4 hRne ha4 => ?_⟩
  let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
  let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
  let c := ∏ p ∈ R, p ^ n.factorization p
  let S_sink := S.filter (fun p => 1 < ordCompl[2] (p + 1) ∧ ordCompl[2] (p + 1) ∣ c)
  change Nat.gcd c (∏ p ∈ S_sink, ordCompl[2] (p + 1)) ≤ max (max A1 A2) (3 ^ A3 * max 1 A4)
  have hsink_dvd : (∏ p ∈ S_sink, ordCompl[2] (p + 1)) ∣ c := sink_prod_dvd_core hn ha4
  rw [Nat.gcd_eq_right hsink_dvd]
  obtain ⟨hpos, hsum⟩ := OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_of_isUnitaryPerfect hn
  rw [OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_eq_prod hpos.ne'] at hsum
  have hO_eq : n.primeFactors.erase 2 = S ∪ R := by
    ext p; simp only [S, R, Finset.mem_erase, Finset.mem_union, Finset.mem_filter]; tauto
  have hSR_disj : Disjoint S R := Finset.disjoint_left.mpr fun p hpS hpR =>
    (Finset.mem_filter.mp hpR).2.2 (Finset.mem_filter.mp hpS).2.2
  have hO_card : (n.primeFactors.erase 2).card = S.card + R.card := by
    rw [hO_eq, Finset.card_union_of_disjoint hSR_disj]
  have h2_mem : 2 ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_two, Nat.dvd_of_factorization_pos (by omega), hpos.ne'⟩
  have hprod_v3 : (∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p)).factorization 3 =
      n.factorization 3 := by
    rw [hsum, Nat.factorization_mul (by decide) hpos.ne', Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd (by decide : ¬ 3 ∣ 2), zero_add]
  have hbounds := product_card_lower_bounds hn ha4
  by_cases hv3_0 : n.factorization 3 = 0
  · -- Branch H1: ¬ 3 ∣ n
    have hnot3 : ¬ 3 ∣ n := fun h3 => by
      have := Nat.prime_three.factorization_pos_of_dvd hpos.ne' h3
      omega
    have hnot3_prod : ∀ q ∈ n.primeFactors, ¬ 3 ∣ 1 + q ^ n.factorization q := by
      intro q hq h3q
      have h3_2n : 3 ∣ 2 * n := hsum ▸ (h3q.trans (Finset.dvd_prod_of_mem _ hq))
      exact hnot3 ((by decide : Nat.Coprime 3 2).dvd_of_dvd_mul_left h3_2n)
    have hev2 : Even (n.factorization 2) := by
      rcases Nat.even_or_odd (n.factorization 2) with hev | hodd
      · exact hev
      · exfalso
        exact hnot3_prod 2 h2_mem ((hmod3 2 (n.factorization 2)).1 ⟨by decide, hodd⟩)
    have hmod3O : ∀ q ∈ n.primeFactors.erase 2, q % 3 = 1 ∨ Even (n.factorization q) := by
      intro q hq
      have hpf := Finset.mem_of_mem_erase hq
      have hqp := Nat.prime_of_mem_primeFactors hpf
      have hq3 : q ≠ 3 := fun h => hnot3 (h ▸ Nat.dvd_of_mem_primeFactors hpf)
      have hmod0 : q % 3 ≠ 0 := fun h0 =>
        hq3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hqp).mp (Nat.dvd_of_mod_eq_zero h0)).symm
      by_cases h1 : q % 3 = 1
      · exact Or.inl h1
      · right
        rcases Nat.even_or_odd (n.factorization q) with hev | hodd
        · exact hev
        · exfalso
          exact hnot3_prod q hpf ((hmod3 q (n.factorization q)).1 ⟨by omega, hodd⟩)
    have hS_mod6 : ∀ p ∈ S, p % 6 = 1 := by
      intro p hp
      have hpO : p ∈ n.primeFactors.erase 2 := hO_eq.symm ▸ Finset.mem_union_left R hp
      have hp_odd : p % 2 = 1 :=
        ((Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).eq_two_or_odd).resolve_left
          (Finset.mem_filter.mp hp).2.1
      have hv1 : n.factorization p = 1 := (Finset.mem_filter.mp hp).2.2
      have hnot_ev : ¬ Even (n.factorization p) := by rw [hv1]; decide
      have h1 : p % 3 = 1 := (hmod3O p hpO).resolve_right hnot_ev
      omega
    have hR_mod3 : ∀ r ∈ R, r % 3 = 1 ∨ Even (n.factorization r) := fun r hr =>
      hmod3O r (hO_eq.symm ▸ Finset.mem_union_right S hr)
    obtain ⟨hO143, ha142⟩ := hbounds.1 hnot3 hev2 hmod3O
    rw [hO_card] at hO143
    exact (hA1 n hn hS4 hRne hnot3 hev2 hO143 ha142 hS_mod6 hR_mod3 hsink_dvd).trans
      ((le_max_left _ _).trans (le_max_left _ _))
  · by_cases hv3_1 : n.factorization 3 = 1
    · -- Branch H2: n.factorization 3 = 1
      have hle1 : (n.primeFactors.filter (fun q => q % 3 = 2 ∧ Odd (n.factorization q))).card ≤ 1 := by
        have hc := hcount3 n.primeFactors (fun q => n.factorization q)
        omega
      have hge1 : 1 ≤ (n.primeFactors.filter (fun q => q % 3 = 2 ∧ Odd (n.factorization q))).card := by
        have h3_2n : 3 ∣ ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) := by
          rw [hsum]
          exact (Nat.dvd_of_factorization_pos (by omega)).mul_left 2
        obtain ⟨q, hq, h3q⟩ := (Nat.prime_three.prime.dvd_finsetProd_iff _).mp h3_2n
        have hqp := Nat.prime_of_mem_primeFactors hq
        have hq_ne3 : q ≠ 3 := by
          intro h3
          rw [h3, hv3_1] at h3q
          norm_num at h3q
        have hmod0 : q % 3 ≠ 0 := fun h0 =>
          hq_ne3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hqp).mp (Nat.dvd_of_mod_eq_zero h0)).symm
        have hq2 : q % 3 = 2 ∧ Odd (n.factorization q) := by
          by_cases h1 : q % 3 = 1
          · exact False.elim ((hmod3 q (n.factorization q)).2 (Or.inl h1) h3q)
          · rcases Nat.even_or_odd (n.factorization q) with hev | hodd
            · exact False.elim ((hmod3 q (n.factorization q)).2 (Or.inr ⟨by omega, hev⟩) h3q)
            · exact ⟨by omega, hodd⟩
        exact Finset.card_pos.mpr ⟨q, Finset.mem_filter.mpr ⟨hq, hq2⟩⟩
      have hcard1 : (n.primeFactors.filter (fun q => q % 3 = 2 ∧ Odd (n.factorization q))).card = 1 := by
        omega
      have h3_notR : 3 ∉ R := fun h => (Finset.mem_filter.mp h).2.2 hv3_1
      have hnot3c : ¬ 3 ∣ c := by
        intro hd
        have hpos_v : 0 < c.factorization 3 :=
          Nat.prime_three.factorization_pos_of_dvd OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R1.core_odd.pos.ne' hd
        have hcz : c.factorization 3 = 0 := by
          dsimp [c]
          rw [OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R1.factorization_core, if_neg h3_notR]
        omega
      have hsink_mod6 : ∀ p ∈ S_sink, p % 6 = 1 := by
        intro p hp
        have hpS := (Finset.mem_filter.mp hp).1
        have hp_prime := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hpS).1
        have hp2 := (Finset.mem_filter.mp hpS).2.1
        have hp_odd : p % 2 = 1 := (hp_prime.eq_two_or_odd).resolve_left hp2
        have hp_ne3 : p ≠ 3 := by
          intro h3
          have hgt := (Finset.mem_filter.mp hp).2.1
          rw [h3] at hgt
          have h4 : ordCompl[2] (3 + 1) = 1 := by
            rw [show (3 + 1 : ℕ) = 2 ^ 2 by norm_num, Nat.prime_two.factorization_pow, Finsupp.single_eq_same]
            norm_num
          omega
        have hmod0 : p % 3 ≠ 0 := fun h0 =>
          hp_ne3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp_prime).mp (Nat.dvd_of_mod_eq_zero h0)).symm
        have hnot3p : ¬ 3 ∣ p + 1 := by
          intro h3p
          have h3ord : 3 ∣ ordCompl[2] (p + 1) := by
            have hcop : Nat.Coprime 3 (2 ^ (p + 1).factorization 2) := (by decide : Nat.Coprime 3 2).pow_right _
            have hsp := Nat.ordProj_mul_ordCompl_eq_self (p + 1) 2
            rw [← hsp] at h3p
            exact hcop.dvd_of_dvd_mul_left h3p
          exact hnot3c (h3ord.trans (Finset.mem_filter.mp hp).2.2)
        have hmod2 : p % 3 ≠ 2 := fun h2 => hnot3p (Nat.dvd_of_mod_eq_zero (by omega))
        omega
      have hodd_branch : Odd (n.factorization 2) →
          ¬ 3 ∣ n.factorization 2 ∧ 10 ≤ S.card + R.card ∧ 11 ≤ n.factorization 2 ∧
          (∀ p ∈ S, p = 3 ∨ p % 6 = 1) ∧ (∀ r ∈ R, r % 3 = 1 ∨ Even (n.factorization r)) := by
        intro hodd2
        have hnot3a : ¬ 3 ∣ n.factorization 2 := by
          intro h3a
          have h9 : 9 ∣ 1 + 2 ^ n.factorization 2 :=
            nine_dvd_one_add_two_pow_of_odd_three_dvd hodd2 h3a
          have h9_prod : 3 ^ 2 ∣ ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) :=
            h9.trans (Finset.dvd_prod_of_mem _ h2_mem)
          have h2le : 2 ≤ (∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p)).factorization 3 :=
            (Nat.prime_three.pow_dvd_iff_le_factorization (hsum ▸ mul_ne_zero (by decide) hpos.ne')).mp h9_prod
          omega
        have hfilt_eq : n.primeFactors.filter (fun q => q % 3 = 2 ∧ Odd (n.factorization q)) = {2} := by
          have h2in : 2 ∈ n.primeFactors.filter (fun q => q % 3 = 2 ∧ Odd (n.factorization q)) :=
            Finset.mem_filter.mpr ⟨h2_mem, by decide, hodd2⟩
          obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hcard1
          rw [hx] at h2in ⊢
          rw [Finset.mem_singleton.mp h2in]
        have hmod3O3 : ∀ q ∈ (n.primeFactors.erase 2).erase 3, q % 3 = 1 ∨ Even (n.factorization q) := by
          intro q hq
          have hq3 : q ≠ 3 := (Finset.mem_erase.mp hq).1
          have hq2 : q ≠ 2 := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hq)).1
          have hpf := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hq)
          have hqp := Nat.prime_of_mem_primeFactors hpf
          have hmod0 : q % 3 ≠ 0 := fun h0 =>
            hq3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hqp).mp (Nat.dvd_of_mod_eq_zero h0)).symm
          by_cases h1 : q % 3 = 1
          · exact Or.inl h1
          · right
            rcases Nat.even_or_odd (n.factorization q) with hev | hodd
            · exact hev
            · exfalso
              have hq_in : q ∈ n.primeFactors.filter (fun r => r % 3 = 2 ∧ Odd (n.factorization r)) :=
                Finset.mem_filter.mpr ⟨hpf, by omega, hodd⟩
              rw [hfilt_eq, Finset.mem_singleton] at hq_in
              exact hq2 hq_in
        obtain ⟨hO10, ha11⟩ := hbounds.2 hv3_1 hodd2 hnot3a hmod3O3
        rw [hO_card] at hO10
        have hS_mod : ∀ p ∈ S, p = 3 ∨ p % 6 = 1 := by
          intro p hp
          by_cases hp3 : p = 3
          · exact Or.inl hp3
          · right
            have hpO3 : p ∈ (n.primeFactors.erase 2).erase 3 :=
              Finset.mem_erase.mpr ⟨hp3, hO_eq.symm ▸ Finset.mem_union_left R hp⟩
            have hp_odd : p % 2 = 1 :=
              ((Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).eq_two_or_odd).resolve_left
                (Finset.mem_filter.mp hp).2.1
            have hnot_ev : ¬ Even (n.factorization p) := by
              rw [(Finset.mem_filter.mp hp).2.2]; decide
            have h1 : p % 3 = 1 := (hmod3O3 p hpO3).resolve_right hnot_ev
            omega
        have hR_mod : ∀ r ∈ R, r % 3 = 1 ∨ Even (n.factorization r) := fun r hr =>
          hmod3O3 r (Finset.mem_erase.mpr ⟨fun h => h3_notR (h ▸ hr),
            hO_eq.symm ▸ Finset.mem_union_right S hr⟩)
        exact ⟨hnot3a, hO10, ha11, hS_mod, hR_mod⟩
      exact (hA2 n hn hS4 hRne ha4 hv3_1 hcard1 hsink_mod6 hodd_branch hsink_dvd).trans
        ((le_max_right _ _).trans (le_max_left _ _))
    · -- Branches H3 & H4: 2 <= n.factorization 3
      have hv3_2 : 2 ≤ n.factorization 3 := by omega
      obtain ⟨hfact, hsum_le, hdvd_c'⟩ := sink_prod_three_factorization hn ha4 hv3_2
      have hcnt_le : (n.primeFactors.filter (fun q => q % 3 = 2 ∧ Odd (n.factorization q))).card ≤
          n.factorization 3 := by
        have hc := hcount3 n.primeFactors (fun q => n.factorization q)
        omega
      have hB3 : (∑ p ∈ S_sink.filter (fun p => p % 3 = 2), (p + 1).factorization 3) ≤ A3 :=
        hA3 n hn hS4 ha4 hv3_2 hcnt_le hsum_le
      have h3pow : 3 ^ (∑ p ∈ S_sink.filter (fun p => p % 3 = 2), (p + 1).factorization 3) ≤ 3 ^ A3 :=
        Nat.pow_le_pow_right (by decide) hB3
      let S_sink' := S_sink.filter (fun p => 1 < ordCompl[3] (ordCompl[2] (p + 1)))
      have hB4 : (∏ p ∈ S_sink', ordCompl[3] (ordCompl[2] (p + 1))) ≤ max 1 A4 := by
        by_cases hR'ne : (R.erase 3).Nonempty
        · have h3_memR : 3 ∈ R := Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr
            ⟨Nat.prime_three, Nat.dvd_of_factorization_pos (by omega), hpos.ne'⟩, by decide, by omega⟩
          have hRcard2 : 2 ≤ R.card := by
            have h1 := Finset.card_erase_add_one h3_memR
            have h2 := Finset.card_pos.mpr hR'ne
            omega
          have ha5 : 5 ≤ n.factorization 2 := by
            have hbud := OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R1.odd_prime_count_le_v2_succ hn
            change 4 ≤ S.card at hS4
            change S.card + R.card ≤ n.factorization 2 + 1 at hbud
            omega
          exact (hA4 n hn hS4 hR'ne hRcard2 ha5 hv3_2 hdvd_c').trans (le_max_right _ _)
        · have hR'emp : R.erase 3 = ∅ := Finset.not_nonempty_iff_eq_empty.mp hR'ne
          have hc'1 : (∏ p ∈ R.erase 3, p ^ n.factorization p) = 1 := by rw [hR'emp, Finset.prod_empty]
          rw [hc'1] at hdvd_c'
          have heq1 : (∏ p ∈ S_sink', ordCompl[3] (ordCompl[2] (p + 1))) = 1 :=
            Nat.dvd_one.mp hdvd_c'
          rw [heq1]
          exact le_max_left _ _
      rw [hfact]
      exact (Nat.mul_le_mul h3pow hB4).trans (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R1_H1_R2_H3_R1
