module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Free.Reading.Limit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tower.Charge.Filtration
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tower.Charge.Word
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tower.Charge.Represent.Reading
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tower.Charge.Repeat.Exchange

/-!
# Relate the mirrored pair on the lattice to the charge quotient

In the unprojected system the second letter is the actual lattice
reflection. After taking the joint limit, projecting this single slot
leaves the entire separated reading unchanged.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Free.Reading

open Filter MeasureTheory
open Critical NonGaussian Scaling QFTInfra.Foundation
open Critical.Interaction hiding radius
open QFTInfra.CFT QFTInfra.Field.CorrelationFunction
open Construction Construction.ContactGrid
open Construction.Response (mesh mesh_vanishing)
open Tier (Space basis)
open scoped Topology InnerProductSpace ContDiff

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {z : Spacing → Spacing}
    {n : ℕ → ℕ} {m k : ℕ} {ι E : Type} {ρ : E → ι} {σ : Fin 2 → ι}
    {Y : ι → PointSource n} {H : PointSource.Collection ι} {l : Fin m → Fin 2}
    {x y : E} {a : Fin m → Space} {Δ : ℝ}
    {S : LatticeFamily} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2}

open Tower.Charge (Realization)

variable [AddCommGroup E] [Module ℝ E] {P : Tower.System ν z n E} {B : ℝ}

theorem project_right (F : Realization P Δ B) (l : Fin m → Fin 2)
    {ζ : Config 2 m} (hζ : Function.Injective (place ζ)) (x : P.carrier) (v : E) :
    correl F.kernel F.point F.spin l x.val v (point ∘ ζ) =
      correl F.kernel (fun u : P.carrier => F.point u.val) F.spin l x (P.project v) (point ∘ ζ) := by
  let e := Equiv.swap (0 : Fin (m+2)) 1
  have ht := Tower.Charge.word_head F.readings F.joint F.degree F.point_eq
    (Fin.cons (F.point x.val) (F.spin ∘ l)) (hζ.comp e.injective) v
  have he (u : E) := F.joint.permute F.readings.growing
    (labels F.point F.spin l x.val u) hζ e
  simp only [e,labels,Tower.Charge.Repeat.swap_cons] at he
  exact ((he v).symm.trans ht).trans (he (P.project v))

theorem reflected_limit (F : Realization P Δ B) (x : P.carrier) (l : Fin m → Fin 2)
    (ζ : Config 2 m) (hζ : Function.Injective ζ) (h₀ : ∀ i, ζ i ≠ 0)
    (hy : ∀ i, ζ i ≠ PointSource.image (1/2)) (ξ : ℕ → Fin m → Site)
    (hξ : Tendsto (fun j => position (mesh (n j)) ∘ ξ j) atTop (𝓝 ζ)) :
    Tendsto (pairWord ν z (P.quotient.source x) (Tower.reflected (P.quotient.source x)) l ξ)
      atTop (𝓝 (correl F.kernel (fun u : P.carrier => F.point u.val) F.spin l x
        (F.symmetry.J (basis 2) x) (point ∘ ζ))) := by
  let v := F.symmetry.act (Tower.planeMotion (basis 2)) x.val
  have hv : (F.source (F.point v)).X = (Tower.reflected (P.quotient.source x)).X := by
    rw [F.point_eq]
    unfold v
    rw [F.symmetry.value, Tower.planeMotion_basis]
    funext j η
    rw [Tower.Motion.act_apply, Tower.Motion.coord_index]
    rfl
  have hi := injective_place hζ h₀ hy
  have hh := limit F.readings.growing F.joint F.spin_eq (F.point_eq x.val) hv l hi hξ
  rw [project_right F l hi x v] at hh
  exact hh

theorem reflected_pair (F : Realization P Δ B) (x : P.carrier) :
    F.kernel 2 ![F.point x.val, F.point (F.symmetry.J (basis 2) x).val]
      ![0,PointSource.image (1/2)] = P.quotient.plane 1 x x := by
  have h₀ : basis 2 ≠ 0 := norm_ne_zero_iff.mp (by rw [Tier.basis_unit]; exact one_ne_zero)
  have ht := Tower.Charge.pairing_eq F.readings F.joint
    (ρ := fun u : P.carrier => F.point u.val) (fun u => F.point_eq u.val)
    h₀ x (F.symmetry.J (basis 2) x)
  have hp : Tower.point (basis 2) = PointSource.image (1/2) :=
    congrArg WithLp.ofLp point_image.symm
  rw [hp,Tower.Readings.G,Tower.point_axis,Tower.Symmetry.J,Tower.planeMotion_basis] at ht
  have he := F.readings.core_axis F.symmetry one_pos x x
  rw [one_smul] at he
  rw [Tower.Symmetry.J,Tower.planeMotion_basis]
  exact ht.trans he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Free.Reading
end
