module

public import ONModel3D.StatisticalMechanics.Stiffness.Continuity.Limit
public import ONModel3D.StatisticalMechanics.Stiffness.Continuity.Pole

/-! The Newton coefficient of a spin component is upper semicontinuous along
reflection positive states whose spin kernels converge at every site. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Continuity

open Filter MeasureTheory
open QFTInfra.LatticeMaximalCorrelation (IsReflectionPositiveState)
open scoped Topology

theorem forall_three {P : Fin 3 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) : ∀ i, P i := by
  intro i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2

/-- An open coordinate box. -/
def openBox (a b : Momentum) : Set Momentum := {k | ∀ i, a i < k i ∧ k i < b i}

theorem isOpen_openBox (a b : Momentum) : IsOpen (openBox a b) := by
  simp only [openBox,Set.ofPred_forall]
  exact isOpen_iInter_of_finite fun i =>
    (isOpen_lt continuous_const (continuous_apply i)).inter
      (isOpen_lt (continuous_apply i) continuous_const)

theorem openBox_nonempty {a b : Momentum} (h : ∀ i, a i < b i) : (openBox a b).Nonempty :=
  ⟨fun i => (a i + b i) / 2,fun i => ⟨by linarith [h i],by linarith [h i]⟩⟩

theorem openBox_interior {a b : Momentum} (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, b i ≤ 1) :
    openBox a b ⊆ interior zone := by
  intro k hk
  rw [interior_zone]
  intro i
  constructor <;> linarith [hk i,ha i,hb i,Real.two_le_pi]

/-- Away from the origin a symbol is bounded on the unit cube. -/
theorem symbol_bounded {K : Site → ℝ} {F : Momentum → ℂ} (hF : HasSymbol K 0 F) :
    ∃ M : ℝ, ∀ k : Momentum, (∀ i, 0 ≤ k i ∧ k i ≤ 1) → (∃ i, 1 / 2 ≤ k i) → (F k).re ≤ M := by
  let C : Set Momentum := Set.Icc 0 1 ∩ ⋃ i, {k | 1 / 2 ≤ k i}
  have hC : IsCompact C := isCompact_Icc.inter_right
    (isClosed_iUnion_of_finite fun i => isClosed_le continuous_const (continuous_apply i))
  have hc : ContinuousOn (fun k => (F k).re) C := by
    rintro k ⟨hk,hi⟩
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hi
    refine (symbol_continuousAt hF ?_ (ne_zero_of_coord i ?_)).continuousWithinAt
    · rw [interior_zone]
      intro m
      have h1 : 0 ≤ k m := hk.1 m
      have h2 : k m ≤ 1 := hk.2 m
      constructor <;> linarith [Real.two_le_pi]
    · have hi' : 1 / 2 ≤ k i := hi
      linarith
  obtain ⟨M,hM⟩ := hC.exists_bound_of_continuousOn hc
  exact ⟨M,fun k hk ⟨i,hi⟩ => (le_abs_self _).trans
    (hM k ⟨⟨fun m => (hk m).1,fun m => (hk m).2⟩,Set.mem_iUnion.mpr ⟨i,hi⟩⟩)⟩

variable {N : ℕ+} {ι : Type*} {l : Filter ι} {ν : ι → ProbabilityMeasure (SpinConfiguration N)}
  {ν₀ : ProbabilityMeasure (SpinConfiguration N)} {u : SpinSpace N}
  {F : ι → Momentum → ℂ} {F₀ : Momentum → ℂ} {A : ι → ℝ} {A₀ : ℝ}

/-- A value at a point with nonzero coordinates is limited by the values of
the limiting symbol on a box closer to the origin. -/
theorem spin_point_lt (hr : ∀ᶠ i in l, IsReflectionPositiveState (ν i).toMeasure)
    (hF : ∀ᶠ i in l, HasSymbol (spinKernel (ν i) u u) 0 (F i))
    (hc : Converges l (fun i => spinKernel (ν i) u u) (spinKernel ν₀ u u) F F₀)
    {p a b : Momentum} (hp : p ∈ interior zone) (ha : ∀ i, 0 ≤ a i) (hab : ∀ i, a i < b i)
    (hb : ∀ i, b i ≤ 1) (hbp : ∀ i, b i ≤ |p i|) {B : ℝ}
    (hB : ∀ k ∈ openBox a b, (F₀ k).re ≤ B) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in l, (F i p).re < B + ε := by
  refine hc.eventually_lt (isOpen_openBox a b) (openBox_nonempty hab) (openBox_interior ha hb) hB
    ?_ hε
  filter_upwards [hr,hF] with i hi hi' k hk
  have hpos (m : Fin 3) : 0 < k m := (ha m).trans_lt (hk m).1
  exact spin_box hi hi' (openBox_interior ha hb hk) hp (fun m => (hpos m).ne')
    fun m => by
      rw [abs_of_pos (hpos m)]
      exact (hk m).2.le.trans (hbp m)

/-- The same bound for boxes with one coordinate at least one half. -/
theorem spin_far_lt (hr : ∀ᶠ i in l, IsReflectionPositiveState (ν i).toMeasure)
    (hF : ∀ᶠ i in l, HasSymbol (spinKernel (ν i) u u) 0 (F i))
    (hc : Converges l (fun i => spinKernel (ν i) u u) (spinKernel ν₀ u u) F F₀) {M : ℝ}
    (hM : ∀ k : Momentum, (∀ i, 0 ≤ k i ∧ k i ≤ 1) → (∃ i, 1 / 2 ≤ k i) → (F₀ k).re ≤ M)
    {p a b : Momentum} (hp : p ∈ interior zone) (ha : ∀ i, 0 ≤ a i) (hab : ∀ i, a i < b i)
    (hb : ∀ i, b i ≤ 1) (hbp : ∀ i, b i ≤ |p i|) (hh : ∃ i, 1 / 2 ≤ a i) :
    ∀ᶠ i in l, (F i p).re < M + 1 := by
  obtain ⟨m,hm⟩ := hh
  refine spin_point_lt hr hF hc hp ha hab hb hbp (fun k hk => ?_) one_pos
  exact hM k (fun i => ⟨(ha i).trans (hk i).1.le,(hk i).2.le.trans (hb i)⟩)
    ⟨m,hm.trans (hk m).1.le⟩

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Continuity
end
