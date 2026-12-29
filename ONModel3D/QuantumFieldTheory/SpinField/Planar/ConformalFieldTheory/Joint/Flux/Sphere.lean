module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.ConformalFieldTheory.Joint.Ward.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.ConformalFieldTheory.Joint.Flux.Velocity
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Assembly.Charge

/-! # From smooth cutoffs to separating spheres

The local law tests the contracted stress tensor against the gradient
of every cutoff that is constant near the insertions. Radial cutoffs
read the flux through a sphere, and this is the conformal Ward identity. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.ConformalFieldTheory.Joint

open Critical NonGaussian QFTInfra.CFT QFTInfra.Foundation QFTInfra.Theory.Symmetry
open Current.Assembly (HasAngles flux_of_angles cons_injective projected)
open Current.Lattice.Contact (gradient gradient_apply)
open Filter MeasureTheory
open scoped Topology ContDiff

variable {G : Mixed} {Δ : ℝ} {n : ℕ} {l : Fin n → Label} {x : Config 2 n}

/-- The stress tensor contracted with a conformal velocity in its second index. -/
def column (G : Mixed) (g : Generator 2) {n : ℕ} (l : Fin n → Label) (x : Config 2 n)
    (i : Fin 3) (y : Point 2) : ℝ :=
  ∑ j, g.velocity y j * G (n+1) (Fin.cons (CurrentStressKernel.tensor i j) l) (Fin.cons y x)

theorem column_continuous (hs : ∀ n l, ContDiffOn ℝ ∞ (G n l) {x | Function.Injective x})
    (g : Generator 2) (l : Fin n → Label) (hx : Function.Injective x) (i : Fin 3) :
    ContinuousOn (column G g l x i) {y | ∀ k, y ≠ x k} :=
  continuousOn_finsetSum _ fun j _ =>
    ((continuous_apply j).comp (velocity_smooth g).continuous).continuousOn.mul
      ((hs _ _).continuousOn.comp
        (continuous_pi fun k => Fin.cases continuous_id (fun _ => continuous_const) k).continuousOn
        fun _ hy => cons_injective hx hy)

/-- The local law in the form used for the flux through a sphere. -/
theorem column_angles (hl : LocalLaw G Δ l) (hx : Function.Injective x) (g : Generator 2) :
    HasAngles (column G g l x) x (response G Δ g l x) := by
  intro ξ hξ hs
  have hc (k : Fin n) : ⇑ξ =ᶠ[𝓝 (x k)] fun _ => ξ (x k) := by
    obtain ⟨a, ha⟩ := hs k
    filter_upwards [ha] with y hy
    rw [hy, ha.self_of_nhds]
  rw [← hl x hx g ξ (fun k => ξ (x k)) (ξ.smooth _) hξ hc]
  refine integral_congr_ae (.of_forall fun y => Finset.sum_congr rfl fun i _ => ?_)
  rw [gradient_apply, column, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => (mul_assoc _ _ _).symm

/-- The conformal Ward identity of one word on every separating sphere. -/
theorem column_flux (hs : ∀ n l, ContDiffOn ℝ ∞ (G n l) {x | Function.Injective x})
    (hl : LocalLaw G Δ l) (hx : Function.Injective x) (g : Generator 2) {c : Point 2} {r : ℝ}
    (hr : 0 < r) (hc : ∀ i, radius (x i - c) ≠ r) :
    IntegrableOn (projected (column G g l x) c r) {y | radius y < r} ∧
      -(3 / r) * (∫ y in {y | radius y < r}, projected (column G g l x) c r y) =
        ∑ i, if radius (x i - c) < r then response G Δ g l x i else 0 :=
  flux_of_angles (column_continuous hs g l hx) (column_angles hl hx g) hr hc

/-- A smooth family with the local law for every word satisfies the
conformal Ward identity. -/
theorem ward_of_law (hs : ∀ n l, ContDiffOn ℝ ∞ (G n l) {x | Function.Injective x})
    (hl : ∀ n (l : Fin n → Label), LocalLaw G Δ l) :
    HasConformalWardIdentity G CurrentStressKernel.tensor
      (CurrentStressKernel.dimension fun _ => Δ) CurrentStressKernel.rotate := by
  intro g n l x hx c r hr hc
  have he : (fun y : Point 2 =>
      let N := (radius y)⁻¹ • y
      ∑ i, ∑ j, N i * g.velocity (c + r • N) j *
        G (n+1) (Fin.cons (CurrentStressKernel.tensor i j) l) (Fin.cons (c + r • N) x)) =
      projected (column G g l x) c r := by
    funext y
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [column, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => mul_assoc _ _ _
  have h := column_flux hs (hl n l) hx g hr hc
  rw [← he] at h
  refine ⟨h.1, ?_⟩
  rw [show ((2 : ℕ) : ℝ) + 1 = 3 by norm_num]
  exact h.2

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.ConformalFieldTheory.Joint
end
