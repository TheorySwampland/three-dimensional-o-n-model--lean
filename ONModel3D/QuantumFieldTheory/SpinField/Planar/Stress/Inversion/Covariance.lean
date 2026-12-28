module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Inversion.Connected
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Inversion.Pointwise
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Conservation.Main
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shell.Wick

/-! Primary covariance and conservation from angular fusion. The magnetic
four-point estimate supplies the small scalar remainder by reflection
at each induction step, before inversion in the next stress slot. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress

open Critical QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open scoped Topology

namespace Inversion

open Filter Matrix Geometry ScalarStressKernel

open Conservation (Permutes Smooth)
open NonGaussian Scaling MeasureTheory QFTInfra.Field.CorrelationFunction

variable {G : ScalarStressKernel 2 (Fin 2)} {K : Kernel 2} {Δ B : ℝ}

theorem primary_of_wick (hd : 1 / 2 < Δ) (hk : Conformal K Δ)
    (hm : ∀ n (l : Fin n → Fin 2) (x : Config 2 n), Function.Injective x →
      G n (.inl ∘ l) x = K n l x)
    (h0 : K 0 Fin.elim0 Fin.elim0 = 1) (hu : UnitTwoPoint K Δ) (hw : Wick K Δ)
    (he : Permutes G) (hr : G.IsReflectionPositive)
    (hc : Regular G) (hg : IsPolarized G)
    (hs : HasPointSplitting G Δ B) (ha : Angular G Δ) :
    G.IsPrimary (fun _ => Δ) := by
  have hS := all_similarities hk hm he hg hs ha
  have ht := all_translations hk hm he hg hs
  have hi := inverts_induction hk hm hc he hg hs ha fun _ ih _ _ y hl =>
    small_on_of_wick hd hm h0 hu hw (pairing_symm he hS) hr ht ih hl y
  exact fun n l x hx => ⟨hS n l x hx, hi n l x hx⟩

theorem small_of_primary (hd : 1 / 2 < Δ)
    (hm : ∀ n (l : Fin n → Fin 2) (x : Config 2 n), Function.Injective x →
      G n (.inl ∘ l) x = K n l x)
    (h0 : K 0 Fin.elim0 Fin.elim0 = 1) (hu : UnitTwoPoint K Δ) (hw : Wick K Δ)
    (he : Permutes G) (hr : G.IsReflectionPositive)
    (hp : G.IsPrimary (fun _ => Δ)) :
    Small G Δ := by
  have hS (n : ℕ) (l : Fin n → Fin 2 ⊕ Tensor) : Similar G Δ l :=
    fun x hx => (hp n l x hx).1
  have ht (n : ℕ) (l : Fin n → Fin 2 ⊕ Tensor) : Translates G l := by
    intro x hx b
    have h1 : transform (1 : Tensor) ∘ l = l := by
      funext i
      cases h : l i <;> simp [h, transform]
    simpa only [h1, Matrix.one_mulVec, one_smul, Real.one_rpow, one_mul] using
      (hp n l x hx).1 1 b 1 (by simp) one_pos
  have hi (n : ℕ) (l : Fin n → Fin 2 ⊕ Tensor) : Inverts G Δ l :=
    fun x hx => (hp n l x hx).2
  exact fun _ l y => small_on_of_wick hd hm h0 hu hw (pairing_symm he hS) hr ht
    (fun n l _ => hi n l) (k := count l) rfl y

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {z : Spacing → Spacing}
    {μ : FieldLaw 2} {S : LatticeFamily}
    {M : MomentFamily 2} {W : JointDistribution 2 (Fin 2)}

/-- For the fixed XY magnetic kernel there is no extra scalar smallness
assumption in the primary law. -/
theorem primary_of_angular
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ)
    (hm : ∀ n (l : Fin n → Fin 2) (x : Config 2 n), Function.Injective x →
      G n (.inl ∘ l) x = K n l x)
    (hc : Regular G) (he : Permutes G) (hr : G.IsReflectionPositive) (hg : IsPolarized G)
    (hs : HasPointSplitting G Δ B) (ha : Angular G Δ) :
    G.IsPrimary (fun _ => Δ) :=
  primary_of_wick h.lower h.primary hm (empty_kernel h.moments) h.normalization
    (fun l _ hx => Fixed.Shell.four_wick hν hS h l hx) he hr hc hg hs ha

/-- The divergence identity follows from primary covariance, so angular
fusion gives the entire mixed conformal structure. -/
theorem isConformal_of_angular
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ)
    (hm : ∀ n (l : Fin n → Fin 2) (x : Config 2 n), Function.Injective x →
      G n (.inl ∘ l) x = K n l x)
    (hc : Smooth G) (he : Permutes G) (hr : G.IsReflectionPositive) (hg : IsPolarized G)
    (hs : HasPointSplitting G Δ B) (ha : Angular G Δ) :
    G.IsConformal (fun _ => Δ) :=
  isConformal_of_polarized hc he hr
    (primary_of_angular hν hS h hm (fun n l => (hc n l).continuousOn) he hr hg hs ha) hg

end Inversion

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress
end
