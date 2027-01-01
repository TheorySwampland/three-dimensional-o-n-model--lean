module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Final.Map
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Final.Match

/-! Expand only the selected support into its actual smaller supports. Each surviving summand leaves a genuine, unmodified exterior collapse. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Final

open Finset
open scoped Classical

open Translation.Reversal (divide recover recurrence Regular marginal convolution pressure diagonal)

variable {E F G : Type} [AddCommGroup E] [Module ℂ E] [AddCommGroup F] [Module ℂ F]
    [AddCommGroup G] [Module ℂ G]
    {t : ℂ} {a : Finset Site → ℂ}
    {X Y A B : Finset Site}

open Acceleration.Register (support lattice size mem_support apart_iff)
open Translation.Reversal (gas split_packet split_support support_split table normalizedPacket)
open Translation.Packet (Reading)

variable {D V P : Finset (Finset Site)} {H : ℝ}

open Acceleration.Register (Geometry output title_singleton mem_output)
open Stress.Fixed.Construction.Mesh.Root.Block (index)
open Translation.Packet (packets mem_packets labels remaining seedRegister outside)
open Translation.Vacuum (pieces distant)

variable {m : ℕ} {r u δ : ℝ} {Z M W : Finset Site} {T S : Finset (Finset Site)}

open Translation.Reversal (child)
open Translation.Packet (Choice assemble within assembled assemble_output disjoint_choice)


open Translation.Reversal (rise descend Legal Final)
open Translation.Packet (branches remainder nextMark scale)
variable {U : ℕ → Finset Site} {j N : ℕ} {z b : Reading}
    {w : ℕ → Finset Site → ℂ} {α : ℂ}

open Translation.Reversal (column columns)
open Translation.Packet (Reading)

def selection (H : ℝ) (V : Finset (Finset Site)) (D : Finset (Finset Site)) :=
  (support V).powerset.filter fun A => Translation.Reversal.split H A ⊆ D

theorem columns_on_left (H : ℝ) (t : ℂ) (z b : Reading) (D V : Finset (Finset Site)) :
    divide t (gas H z) (active H D (trace H b)) (support V) =
      ∑ A ∈ selection H V D, column t (gas H z) (support V) A • trace H b A := by
  funext Q
  let L : Word →ₗ[ℂ] ℂ := LinearMap.proj Q
  rw [Finset.sum_apply,selection,sum_filter]
  change L (divide t (gas H z) (active H D (trace H b)) (support V)) = _
  rw [apply_divide,columns t _ _ (Subset.refl (support V))]
  refine sum_congr rfl fun A _ => ?_
  simp only [active]
  split <;> simp [L]

theorem selection_eq (g : Geometry m H r u δ)
    (hv : V ∈ packets H (pieces (lattice H) Z))
    (ht : T ∈ packets H (distant (lattice H) P (M.image (index 0 m) ∪ output m V)))
    (hr : Regular t (gas H z) Z) (b : Reading) :
    child m H (pieces (lattice H) Z) (outside H Z M) t z b V T =
      ∑ A ∈ selection H V (outside H Z M),
        column t (gas H z) (support V) A * ordinary m H Z t z b A T := by
  let e : Finset Site → Word →ₗ[ℂ] ℂ := fun Q => LinearMap.proj Q
  rw [pass (o := e) (l := trace H b) plug g hv ht hr (fun _ _ _ _ _ _ => rfl),
    columns_on_left,map_sum plug,LinearMap.sum_apply]
  refine sum_congr rfl fun A _ => ?_
  rw [map_smul,LinearMap.smul_apply,smul_eq_mul,apply_raised]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Final
end
