module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Ratio.Trace.Near.Expand

/-! The positive and the negative part of a window, and the bound for the reflected form of two
centred neutral words of the same length times one ordinary window, arrival/hilbert.md (2). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Ratio.Trace

open MvPolynomial MeasureTheory
open Duration (Window window windowed two)

variable {N : ℕ+} {β : ℝ} {i j : Fin N} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {K x : ℝ} {p d : Window}

/-- The positive or the negative part of a window. -/
def part (s : Bool) (d : Window) : Window :=
  d.mapRange (fun a => if s then max a 0 else max (-a) 0) (by cases s <;> simp)

theorem part_apply (s : Bool) (d : Window) (y : Site) :
    part s d y = if s then max (d y) 0 else max (-d y) 0 := Finsupp.mapRange_apply

theorem part_nonneg (s : Bool) (d : Window) : 0 ≤ part s d := fun y => by
  rw [part_apply]
  cases s <;> simp

theorem part_le (s : Bool) (d : Window) (y : Site) : part s d y ≤ |d y| := by
  rw [part_apply]
  cases s
  · simpa using neg_le_abs (d y)
  · simpa using le_abs_self (d y)

theorem part_sub (d : Window) : part true d - part false d = d := by
  ext y
  rw [Finsupp.sub_apply, part_apply, part_apply]
  rcases le_total 0 (d y) with h | h <;> simp [h]

theorem part_support (s : Bool) (d : Window) : (part s d).support ⊆ d.support :=
  Finsupp.support_mapRange

theorem part_total (s : Bool) (d : Window) :
    ((part s d).sum fun _ a => a) ≤ d.sum fun _ a => |a| := by
  rw [Finsupp.sum, Finset.sum_subset (part_support s d) fun y _ hy => Finsupp.notMem_support_iff.mp hy]
  exact Finset.sum_le_sum fun y _ => part_le s d y

theorem two_part_le (h : Threshold.BoundaryState β ν) (hij : i ≠ j) (hp : 0 ≤ p) (s : Bool) :
    two i j ν p (part s d) ≤ two i j ν p (d.mapRange (fun a => |a|) abs_zero) := by
  have h1 : 0 ≤ two i j ν p (d.mapRange (fun a => |a|) abs_zero - part s d) :=
    Duration.windowed_nonneg h hij (by simpa using hp) (by
      simp only [Multiset.mem_singleton, forall_eq]
      intro y
      rw [Finsupp.sub_apply, Finsupp.mapRange_apply]
      exact sub_nonneg.mpr (part_le s d y))
  rw [← twoMap_apply, map_sub, twoMap_apply, twoMap_apply] at h1
  linarith

/-- The words of the page after the split, with the windows in their natural units. -/
theorem anti_part (hx : x ≠ 0) (p d : Window) :
    leg p * anti d = leg (x • p) * anti (x⁻¹ • part true d) -
      leg (x • p) * anti (x⁻¹ • part false d) := by
  have h1 : anti d = anti (part true d) - anti (part false d) := by
    conv_lhs => rw [← part_sub d]
    exact map_sub antiMap _ _
  have h2 : (C x : Word) * C x⁻¹ = 1 := by rw [← C_mul, mul_inv_cancel₀ hx, C_1]
  rw [leg_smul, anti_smul, anti_smul, h1]
  linear_combination (-(leg p * (anti (part true d) - anti (part false d)))) * h2

/-- The form of two centred words times `q`. -/
theorem pair_le (h : Threshold.BoundaryState β ν) (hij : i ≠ j) (hN : 2 ≤ N.val) (hK : 1 ≤ K) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ (D : ℕ) (x : ℝ) (q P : Window) (k : Fin 3) (up : Bool), 2 ≤ D → 0 ≤ x →
      x ≤ √(D:ℝ) → 0 ≤ q → (∀ y, √(D:ℝ) ^ 5 * q y ≤ 1) → q.support ⊆ box (D / 4) →
      IsLeg D (K * x) P → ∀ n ≤ 2, ∀ M M' : Multiset Window, M.card = n → M'.card = n →
        (∀ w ∈ M, IsLeg D (K * x) w ∧ two i j ν P w ≤ K) →
        (∀ w ∈ M', IsLeg D (K * x) w ∧ two i j ν P w ≤ K) →
          |reflected i j ν k (height up D) (centre i j ν q (legs (Multiset.replicate n P) M))
            (centre i j ν q (legs (Multiset.replicate n P) M'))| ≤
              A * (x / √(D:ℝ)) ^ ((1 / 2 : ℝ) ^ 5) := by
  set L := 46875 * K ^ 2 with hL
  have hL1 : 1 ≤ L := by nlinarith
  obtain ⟨G, hG, dec⟩ := decouple (ν := ν) h hij hL1 (l := 5) (by norm_num) 5
  have hcap : 1 ≤ cap L 5 := cap_one hL1 (by norm_num)
  refine ⟨(1 + cap L 5) * G, by positivity, ?_⟩
  intro D x q P k up hD hx hx1 hq hh hqs hP n hn M M' hM hM' hMm hMm'
  have hD0 : (0:ℝ) < D := by exact_mod_cast (show 0 < D by omega)
  set e := x / √(D:ℝ) with he
  have he0 : 0 ≤ e := by positivity
  have he1 : e ≤ 1 := (div_le_one (Real.sqrt_pos.mpr hD0)).mpr hx1
  have l1 : ∀ v ∈ Multiset.replicate n P, IsLeg D (K * x) v := fun v hv =>
    Multiset.eq_of_mem_replicate hv ▸ hP
  have l3 : ∀ {S : Multiset Window}, (∀ w ∈ S, IsLeg D (K * x) w ∧ two i j ν P w ≤ K) →
      ∀ v ∈ Multiset.replicate n P, ∀ w ∈ S, two i j ν v w ≤ K := fun hS v hv w hw => by
    rw [Multiset.eq_of_mem_replicate hv]
    exact (hS w hw).2
  have sp := split_legs (k := k) (up := up) h hij hN hD hK hx hx1 hq hh hqs l1
    (fun v hv => (hMm v hv).1) l1 (fun v hv => (hMm' v hv).1) (l3 hMm) (l3 hMm')
  have s0 := split_legs (P' := 0) (M' := 0) (k := k) (up := up) h hij hN hD hK hx hx1 hq hh
    hqs l1 (fun v hv => (hMm' v hv).1) (by simp) (by simp) (l3 hMm') (by simp)
  rw [← he, ← hL] at sp s0
  have sq := sp.mono le_rfl (Q' := {q}) (by simp) le_rfl (L' := {image k (height up D) q}) (by simp)
  have g1 := dec e _ _ _ _ he0 he1 sp (by simp [hM]) (by simp [hM']) (by simp [hM']; omega)
    (by simp [hM']; omega)
  have g2 := dec e _ _ _ _ he0 he1 sq (by simp [hM]) (by simp) (by simp; omega) (by simp; omega)
  have g3 : |windowed i j ν (Multiset.replicate n P) M'| ≤ cap L 5 := by
    have s1 := s0.mono le_rfl (Multiset.zero_le _) le_rfl (Multiset.zero_le _)
    obtain ⟨⟨m1, m2⟩, -⟩ := s1.single h hij hL1 (l := 5) (by norm_num) (by simp; omega)
    rwa [abs_of_nonneg m1]
  rw [reflected_centre]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul]
  have g4 := mul_le_mul g3 g2 (abs_nonneg _) (by linarith)
  linarith

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Ratio.Trace
end
