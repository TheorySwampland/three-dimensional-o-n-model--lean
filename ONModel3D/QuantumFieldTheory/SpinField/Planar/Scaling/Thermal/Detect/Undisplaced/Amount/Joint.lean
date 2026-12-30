module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Amount.Split
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Amount.Joint
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Amount
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Undisplaced.Amount.Change
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Undisplaced.Amount.Table
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Undisplaced.Amount.Estimate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Undisplaced.Grid.Control
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Undisplaced.Root.Reflection
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Undisplaced.Root.Plan
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Wall

/-! The joint mass of all changes of a paired grid. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Mesh.Root.Nets

open Stress Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Mesh Stress.Fixed.Construction.Mesh.Root Stress.Fixed.Construction.Mesh.Root.Nets

section

variable {β : ℝ}

open MeasureTheory QFTInfra.Foundation StatisticalMechanics.PhaseDiagram
open QFTInfra.Lattice.MaximalCorrelation renaming translate → moveSpin
open NonGaussian

private def Size (ν : Grid.Law) (X : Observable) (A : ℝ) : Prop :=
  Integrable X ν.toMeasure ∧ (∫ σ, |X σ| ∂ν.toMeasure) ≤ 2 * A

private theorem size_sub {ν : Grid.Law} {X Y : Observable} {A B : ℝ}
    (h : Size ν X A) (g : Size ν Y B) : Size ν (X - Y) (A + B) := by
  refine ⟨h.1.sub g.1,(integral_mono (h.1.sub g.1).abs (h.1.abs.add g.1.abs)
    (fun σ => abs_sub _ _)).trans ?_⟩
  simp only [Pi.add_apply]
  rw [integral_add h.1.abs g.1.abs,mul_add]
  exact add_le_add h.2 g.2

private theorem size_add {ν : Grid.Law} {X Y : Observable} {A B : ℝ}
    (h : Size ν X A) (g : Size ν Y B) : Size ν (X + Y) (A + B) := by
  have hg : Size ν (-Y) B := ⟨g.1.neg,by simpa only [Pi.neg_apply,abs_neg] using g.2⟩
  simpa only [sub_neg_eq_add] using size_sub h hg

private theorem size_sum {ν : Grid.Law} {I : Type} [Fintype I]
    {X : I → Observable} {A : I → ℝ}
    (h : ∀ i, Size ν (X i) (A i)) : Size ν (∑ i, X i) (∑ i, A i) := by
  have hi := integrable_finsetSum' Finset.univ fun i _ => (h i).1
  have hi' (i : I) (_ : i ∈ Finset.univ) := (h i).1.abs
  refine ⟨hi,(integral_mono hi.abs (integrable_finsetSum _ hi') ?_).trans ?_⟩
  · intro σ
    simp only [Finset.sum_apply]
    exact Finset.abs_sum_le_sum_abs _ _
  · rw [integral_finsetSum _ hi',Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => (h i).2

variable (N : Nets) (W : Grid.Window) {ν : Grid.Law} {r : ℕ} {ω : Sample} {k : Nets.Label}
    {S : Finset Nets.Label}

private theorem size_row (hν : Row β ν) (hc : N.Comparable)
    (p : Part) (hr : 6 * N.reach ≤ r) (ha : N.anchor ω k = 0)
    (hs : S ⊆ N.larger.cut ω k) (i : ↥S) :
    Size ν (N.rowError W ν p r ω k S i) (N.discrepancy W ν p r ω k S i) := by
  rw [rowError,(Nets.localRead_eq N) W hν p hr ha hs]
  exact centered_difference ((Nets.row_integrable N) W hν hc p r ω k S i)
    ((Nets.row_integrable N) W hν hc p r ω k (N.focus ω S i) (N.own ω S i))

private theorem size_old (hν : Row β ν) (hc : N.Comparable)
    (p : Part) (hr : 6 * N.reach ≤ r) (ha : N.anchor ω k = 0) (i : ↥(N.patch ω k)) :
    Size ν (N.oldError W ν p r ω k i) (N.oldCost W ν p r ω k i) := by
  rw [oldCost]
  by_cases hi : i.val ∈ N.cut ω k
  · rw [ite_eq_left hi]
    exact size_sub ((Nets.size_row N) W hν hc p hr ha (N.patch_subset ω k) (N.oldEntry ω k i))
      ((Nets.size_row N) W hν hc p hr ha (S := N.patch ω k) (Finset.filter_subset _ _) i)
  · rw [ite_eq_right hi,N.far_eq W ν p r ω k i hi]
    exact centered_difference
      ((Nets.row_integrable N) W hν hc p r ω k (N.enlarged ω k) (N.oldEntry ω k i))
      ((Nets.row_integrable N) W hν hc p r ω k (N.patch ω k) i)

theorem total_split_le (hν : Row β ν) (hc : N.Comparable) (p : Part)
    (hr : 6 * N.reach ≤ r) (ha : N.anchor ω k = 0) :
    let F := Chain.fullRead (N.largeTable W ν r ω k) ν (N.depth k.1) p
    let G := Chain.fullRead (N.patchTable W ν r ω k) ν (N.depth k.1) p
    (∫ σ, |total r (N.changes W ν p k.1 ω) σ -
      (Grid.centered ν F σ - Grid.centered ν G σ)| ∂ν.toMeasure) ≤
      N.splitCost W ν p r ω k := by
  have h := size_add ((Nets.size_row N) W hν hc p hr ha (N.patch_subset ω k) (N.insertEquiv ω k none))
    (size_sum ((Nets.size_old N) W hν hc p hr ha))
  rw [← (Nets.error_split N) W p r ω k hν hc hr ha] at h
  exact h.2

end

section

variable {β : ℝ}

open MeasureTheory QFTInfra.Foundation StatisticalMechanics.PhaseDiagram
open QFTInfra.Lattice.MaximalCorrelation renaming translate → moveSpin
open NonGaussian

variable (N : Nets) (W : Grid.Window) {ν μ : Grid.Law} {M : ℝ} {r : ℕ}

theorem changes_bound (hν : Row β ν) (hc : N.Comparable)
    (p : Part) (b : Bool) (hr : 2 * N.reach ≤ r) (hM : ∀ b, N.depth b ≤ M) :
    ∀ u ∈ box r, ∃ C : ℝ, ∀ ω σ, |N.changes W ν p b ω u σ| ≤ C :=
  fun u _ => ⟨_,fun ω => ((Nets.changes_uniform N) W hν hc p b hr hM ω u).pointwise⟩

theorem mass_moment (hν : Row β ν) (hc : N.Comparable)
    (p : Part) (b : Bool) (hr : 2 * N.reach ≤ r) (hM : ∀ b, N.depth b ≤ M)
    (hμ : Grid.Input β ν r μ) (ω : Sample) :
    let f := fun σ => mass r (N.changes W ν p b) (ω, σ)
    MemLp f 6 μ.toMeasure ∧ lpNorm f 6 μ.toMeasure ≤ jointPrice N.k W * M ^ 27 := by
  let X := N.changes W ν p b ω
  let Y := fun u σ => |X u σ|
  have h (u) := ((Nets.changes_estimate N) W hν hc p b hr hM ω u).moment μ hμ
  have hy (u) : MemLp (Y u) 6 μ.toMeasure := by
    simpa only [Y,X,Real.norm_eq_abs] using! (h u).1.norm
  dsimp only
  rw [show (fun σ => mass r (N.changes W ν p b) (ω, σ)) = ∑ u ∈ box r, Y u by
    funext σ
    rw [Finset.sum_apply]
    rfl]
  refine ⟨memLp_finsetSum' _ (fun u _ => hy u),
    (lpNorm_sum_le (fun u _ => hy u) (by norm_num)).trans ?_⟩
  have hb (u) : lpNorm (Y u) 6 μ.toMeasure ≤ N.incidence ω b u *
      (2 * (rootPrice N.k W * M ^ 24)) := by
    unfold Y X
    rw [lpNorm_fun_abs (h u).1.aestronglyMeasurable]
    exact (h u).2
  refine (Finset.sum_le_sum (fun u _ => hb u)).trans ?_
  rw [← Finset.sum_mul]
  have hh := rootPrice_pos W N.k
  refine (mul_le_mul_of_nonneg_right (N.incidence_sum hc hM ω b (box r))
    (by positivity : 0 ≤ 2 * (rootPrice N.k W * M ^ 24))).trans_eq ?_
  unfold jointPrice
  ring

theorem joint_mass (hν : Row β ν) (hc : N.Comparable)
    (p : Part) (b : Bool) (hr : 2 * N.reach ≤ r) (hM : ∀ b, N.depth b ≤ M)
    (hμ : Grid.Input β ν r μ) :
    let Q := (N.palmLaw b).toMeasure.prod μ.toMeasure
    MemLp (mass r (N.changes W ν p b)) 6 Q ∧
      lpNorm (mass r (N.changes W ν p b)) 6 Q ≤ jointPrice N.k W * M ^ 27 := by
  have hp := jointPrice_pos W N.k
  have hm := (N.depth_one false).trans (hM false)
  have he : Measurable (mass r (N.changes W ν p b)) :=
    Finset.measurable_fun_sum _ fun u _ => (N.measurable_changes W ν p b u).abs
  simpa only [Nat.cast_ofNat] using! Grid.joint_moment (μ := μ)
    (π := (N.palmLaw b).toMeasure)
    (F := fun ω σ => mass r (N.changes W ν p b) (ω, σ))
    (by decide : 1 ≤ 6) (by positivity : 0 ≤ jointPrice N.k W * M ^ 27)
    he (fun ω => by
      simpa only [Nat.cast_ofNat] using! (Nets.mass_moment N) W hν hc p b hr hM hμ ω)

end

section

variable {β : ℝ}

open MeasureTheory QFTInfra.Foundation StatisticalMechanics.PhaseDiagram
open QFTInfra.Lattice.MaximalCorrelation renaming translate → moveSpin
open NonGaussian

variable (N : Nets) (W : Grid.Window) {ν : Grid.Law} {M : ℝ} {r : ℕ}

private theorem integral_le_sixth {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω}
    [IsProbabilityMeasure Q] {f : Ω → ℝ} (hf : MemLp f 6 Q) :
    (∫ x, f x ∂Q) ≤ lpNorm f 6 Q := by
  refine le_trans (le_abs_self _) ?_
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm f).trans ?_
  rw [← lpNorm_one_eq_integral_norm hf.aestronglyMeasurable, ← toReal_eLpNorm,
    ← toReal_eLpNorm]
  exact ENNReal.toReal_mono hf.eLpNorm_ne_top
    (eLpNorm_le_eLpNorm_of_exponent_le (by norm_num))

private theorem section_integrable {X : Sample → Observable} {π : Measure Sample}
    [IsProbabilityMeasure π]
    (hm : Measurable (fun z : Sample × SpinConfiguration 2 => X z.1 z.2))
    {C : ℝ} (hC : ∀ ω σ, |X ω σ| ≤ C) (σ : SpinConfiguration 2) :
    Integrable (fun ω => X ω σ) π := by
  have hv : Measurable (fun ω : Sample => (ω,σ)) := measurable_id.prodMk measurable_const
  have h : Measurable (fun ω => X ω σ) := hm.comp hv
  refine Integrable.of_bound h.aestronglyMeasurable C (.of_forall fun ω => ?_)
  exact (Real.norm_eq_abs _).trans_le (hC ω σ)

theorem planBound (hν : Row β ν) (hc : N.Comparable)
    (p : Part) (b : Bool) (hr : 2 * N.reach ≤ r) (hM : ∀ b, N.depth b ≤ M)
    (he : Function.Even W.value) :
    PlanBound β (N.palmLaw b).toMeasure ν r (N.changes W ν p b) (jointPrice N.k W * M ^ 27) := by
  have h₀ := ((Nets.joint_mass N) W hν hc p b hr hM (Or.inl rfl)).1
  have h₁ := (Nets.joint_mass N) W hν hc p b hr hM (μ := freeCube β r) (Or.inr ⟨r,le_rfl,rfl⟩)
  have h₂ := (Nets.joint_mass N) W hν hc p b hr hM (μ := freeCube β (2*r))
    (Or.inr ⟨2*r,by omega,rfl⟩)
  refine ⟨lpNorm_nonneg.trans h₁.2, fun u _ => N.measurable_changes W ν p b u, ?_, ?_,
    fun u _ ω => ((Nets.changes_uniform N) W hν hc p b hr hM ω u).support,
    fun u _ => .of_forall fun ω => ((Nets.changes_uniform N) W hν hc p b hr hM ω u).mean,
    ⟨flip,N.preserving_palm_flip b, fun u _ => (Nets.changes_reflect N) b W ν p hν he u⟩,
    h₁.1.integrable (by norm_num), (integral_le_sixth h₁.1).trans h₁.2, h₂.1, h₂.2⟩
  · intro u hu σ
    obtain ⟨C,hC⟩ := (Nets.changes_bound N) W hν hc p b hr hM u hu
    exact section_integrable (X := fun ω => N.changes W ν p b ω u)
      (N.measurable_changes W ν p b u) hC σ
  · intro u hu
    refine (h₀.mono_exponent (by norm_num : (2 : ENNReal) ≤ 6)).mono'
      (N.measurable_changes W ν p b u).aestronglyMeasurable (.of_forall fun x => ?_)
    rw [Real.norm_eq_abs]
    exact Finset.single_le_sum (f := fun v => |N.changes W ν p b x.1 v x.2|)
      (fun _ _ => abs_nonneg _) hu

end

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Mesh.Root.Nets
end
