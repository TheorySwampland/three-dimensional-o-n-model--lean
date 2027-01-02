module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Display.Mix

/-! Each assignment of actual magnetic samples produces the old charged diagram and every measured letter in the same spatial frame. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Display

open Finset Network Network.Flow Acceleration Calibration
open Letter.Period.Magnetic
open Initial (Tested)
open Initial.Place (act compose)
open Letter.Period.Magnetic.Recovery (reprice reprice_point reprice_tested)
open Letter.Period.Magnetic.Recovery.Seed (act_compose)
open Report (tile tile_zero)
open Function (update update_self update_of_ne update_eq_self)
open Support (Space Fiber)
open Slot (Mass Local)
open Mark.Tree (nodes)
open Critical (Spacing)
open Stress.Fixed.Construction.Mesh.Root (embed)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Circuit.Action (Port moved)
open Exterior (Reading)
open scoped Classical

variable {κ ι α : Type} {F : Frame κ} {u v r H δ : ℝ} {m n : ℕ} {B : Finset Site}
    (g : Cluster.Scheme F u r H δ m n) {η θ : Wide}
    {D : ι → Route} {G : Finset ι}
local notation "v₀" => r*(1/2+δ)
set_option maxHeartbeats 1200000
variable [Fintype ι] [DecidableEq ι] [DecidableEq α]
    (π : α ↪ ι) {x : α → Site} (hx : ∀ i, (D (π i)).kind = .letter (x i))
    (hw : η.val ≤ θ.val) (z : Sample F u (r*(1/2+δ)) r D)
    {a : Input F u (r*(1/2+δ)) r D → Space F (r*(1/2+δ)) r B}
    {Q : Space F (r*(1/2+δ)) r B →L[ℝ] ℝ}
local notation "W₀" => reprice (F := F) (le_refl u) hw
variable [Fintype α] (hG : G = univ.image π)
    {o : F.Tables} {O : Family}

def retained (G : Finset ι) :=
  (Gᶜ).biUnion (fun i => spot g (D i) (z i))

def replay (D : ι → Route) (x : α → Site) (y : α → Slot.Local F u) :=
  univ.biUnion (fun j => (nodes (y j).val).image (act (frame g (x j) (D (π j)).depth)))

omit [DecidableEq α] in
include hG in
theorem locations (y : α → Slot.Local F u) :
    placed g (atoms π hx z y) = retained g z G ∪ replay g π D x y := by
  ext p
  simp only [placed,retained,replay,mem_union,mem_biUnion,mem_univ,true_and,mem_compl]
  constructor
  · rintro ⟨i,hi⟩
    by_cases hm : ∃ j, π j = i
    · obtain ⟨j,rfl⟩ := hm
      rw [atoms,adjoin_at,local_at] at hi
      exact Or.inr ⟨j,hi⟩
    rw [atoms,adjoin_off _ _ _ i hm] at hi
    exact Or.inl ⟨i,by simpa only [hG,mem_image,mem_univ,true_and] using hm,hi⟩
  rintro (⟨i,hi,hp⟩|⟨j,hp⟩)
  · have hm : ¬ ∃ j, π j = i := by simpa only [hG,mem_image,mem_univ,true_and] using hi
    exact ⟨i,by rw [atoms,adjoin_off _ _ _ i hm]; exact hp⟩
  exact ⟨π j,by rw [atoms,adjoin_at,local_at]; exact hp⟩

omit [DecidableEq α] in
include hG in
theorem observed (ha : Realized g η D a) (hQ : Reading η o O Q) (y : α → Slot.Local F u) :
    ∃ p : Fiber F (v₀) r B, nodes p.val = retained g z G ∪ replay g π D x y ∧
      reader π hx hw z Q a (Slot.point θ ∘ y) =
        Flow.value F.cost F.period_pos o η.width (Flow.join O p.val) := by
  obtain ⟨p,hp,hn⟩ := ha.points (atoms π hx z y)
  refine ⟨p,hn.trans (locations g π hx z hG y),?_⟩
  rw [reader,blend_at,hp,hQ.point]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Display
end
