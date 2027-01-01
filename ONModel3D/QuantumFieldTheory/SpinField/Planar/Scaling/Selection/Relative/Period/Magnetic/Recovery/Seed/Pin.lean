module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Seed.Marginal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Seed.Canopy

/-! The zero-generation panel on the unit frame has the same exterior tests as its one input. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Seed

open MeasureTheory Network Network.Flow
open QFTInfra.Foundation (Point)
open Critical (Spacing)
open Placement (Layout)
open Flow.Slot (Mass)
open scoped Topology Classical

variable {κ : Type} {F : Network.Flow.Frame κ} {u q v s b : ℝ} {k n : ℕ}
    {L : Layout F u u k} {S : Set (Point 2)} {a c : Spacing}

open UniqueCFT.Rigidity.Arc (Jet)
open Initial.Place (act compose)
open Mark.Tree (nodes)
open Recovery.Local (letter multiply)
open Flow.Slot (point)
open Finset

variable {η : Wide} {P : Probes n F u} {R : Family → Jet ℂ n}
    {t : ℕ} {O : Family}


open Stress.Fixed.Construction.Mesh.Root (embed)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open Full (Child probability)
variable {J : Type} [Fintype J] {m d : ℕ} {l : ℝ}
    {X D : Finset Site} {K : Reference.Channel (width m) J}

variable (p : Full.Chart η P R) (hr : Initial.Place.Invariant F R)
    (hA : 1 ≤ F.protect) (hu : u < 1/2) (ho : Exterior F u O)

theorem pin_nodes (A : Layout F u u 1) (h : frameAt A 0 = Network.Flow.Frame.unit)
    (x : Fin 1 → Flow.Slot.Local F u) :
    nodes (A.assemble x).val = nodes (x 0).val := by
  ext z
  rw [slot_nodes]
  constructor
  · rintro ⟨i,w,hw,rfl⟩
    rw [Subsingleton.elim i 0] at hw ⊢
    rw [h,unit_act]
    exact hw
  exact fun hz => ⟨0,z,hz,by rw [h,unit_act]; rfl⟩

include p hr ho in
theorem pin_product (A : Layout F u u 1) (h : frameAt A 0 = Network.Flow.Frame.unit)
    (x : Values n (Mass F u)) :
    pair (P O) (multiply n (A.product η hA hu) (fun _ => x)) = pair (P O) x := by
  conv_rhs => rw [← multiply_one x]
  change pair _ (blend Local.factor (fun σ : Fin 1 → Index n =>
    A.product η hA hu (fun i => x (σ i)))) =
      pair _ (blend Local.factor (fun σ : Fin 1 → Index n => x (σ 0)))
  rw [blend_pair,blend_pair]
  refine sum_congr rfl fun σ _ => congrArg (Local.factor σ * ·) ?_
  refine normal_scalar p (product_normal A η hA hu) singleton_normal (fun w => ?_)
    (fun i => x (σ i))
  rw [Function.comp_def,A.product_point,p.point_eq,p.point_eq]
  refine Full.Pad.same_nodes hr (ho.join hA _) (ho.join hA _) ?_
  rw [Mark.Tree.nodes_join,Mark.Tree.nodes_join,pin_nodes A h]

include p hr ho in
theorem pin_panel (U : Values n (J → Mass F u)) (j : J)
    {A : Layout F u u D.card} (h : D = {0}) (w : ↥D) (hg : OnGrid D A 1) :
    pair (P O) (panel η hA hu U A (fun z => if z w = j then 1 else 0)) =
      pair (P O) (letter U j) := by
  subst D
  have h₀ (i : ↥({0} : Finset Site)) : i.val = 0 := mem_singleton.mp i.property
  have hw (i : ↥({0} : Finset Site)) : i = w := Subtype.ext ((h₀ i).trans (h₀ w).symm)
  have hA₀ : frameAt A (0 : Fin 1) = Network.Flow.Frame.unit := by
    refine Prod.ext ?_ (Subtype.ext (hg.scale _))
    refine (hg.center (0 : Fin 1)).trans ?_
    rw [h₀,map_zero,smul_zero]
    rfl
  rw [panel,pair_vector,sum_eq_single_of_mem (fun _ => j) (mem_univ _)]
  · rw [ite_eq_left rfl,one_mul]
    exact pin_product p hr hA hu ho A hA₀ (letter U j)
  intro z _ hz
  have he : z w ≠ j := fun e => hz (funext fun i => (congrArg z (hw i)).trans e)
  rw [ite_eq_right he,zero_mul]


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Seed
end
