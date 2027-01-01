module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Register.Fiber
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Packet.Choice

/-! Each choice is an input family together with the independent sites that register it. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Draw

open Finset Reference
open Precision.Count (Connected)
open Stress.Fixed.Construction.Mesh.Root
open Block (width width_pos)
open Acceleration.Register (Packet support size span region Geometry lattice mem_support subset_support)
open Translation.Vacuum (blocks touch)
open scoped Classical

variable {X Y Z M : Finset Site} {x y z : Site} {H r u δ : ℝ} {m k n : ℕ}
    {D E S T P V W : Finset (Finset Site)} {p q a b : Marked} {C C' : Finset Marked}

def choices (m : ℕ) (H : ℝ) (S : Finset (Finset Site)) (Y : Finset Site) : Finset Marked :=
  S.powerset.sigma fun D =>
    univ.filter fun v : Draw.Mark D => Draw.Cluster m H v ∧ output m v = Y

theorem mem_choices {p : Marked} :
    p ∈ choices m H S Y ↔ p.1 ⊆ S ∧ Draw.Cluster m H p.2 ∧ output m p.2 = Y := by
  simp only [choices,mem_sigma,mem_powerset,mem_filter,mem_univ,true_and]

def Covers (m : ℕ) (H : ℝ) (Y : Finset Site) (S : Finset (Finset Site)) : Prop :=
  ∀ p : Marked, Draw.Cluster m H p.2 → output m p.2 = Y → p.1 ⊆ S


abbrev Choice (m : ℕ) (H : ℝ) (S T : Finset (Finset Site)) :=
  ∀ Y : ↥T, ↥(choices m H S Y.val)

def Includes (m : ℕ) (H : ℝ) (S P : Finset (Finset Site)) :=
  ∀ p : Marked, p.1 ⊆ S → Draw.Cluster m H p.2 → output m p.2 ∈ P

def ensemble (c : Choice m H S T) : Finset Marked := T.attach.image fun Y => (c Y).val

def domain (C : Finset Marked) : Finset (Finset Site) := C.biUnion Sigma.fst

def assemble (c : Choice m H S T) := domain (ensemble c)

theorem mem_domain : X ∈ domain C ↔ ∃ p ∈ C, X ∈ p.1 := mem_biUnion

theorem mem_ensemble {c : Choice m H S T} :
    p ∈ ensemble c ↔ ∃ Y, (c Y).val = p := by
  simp only [ensemble,mem_image,mem_attach,true_and]

theorem mem_assemble {c : Choice m H S T} :
    X ∈ assemble c ↔ ∃ Y, X ∈ (c Y).val.1 := by
  rw [assemble,mem_domain]
  constructor
  · rintro ⟨p,hp,hX⟩
    obtain ⟨Y,rfl⟩ := mem_ensemble.mp hp
    exact ⟨Y,hX⟩
  rintro ⟨Y,hY⟩
  exact ⟨_,mem_ensemble.mpr ⟨Y,rfl⟩,hY⟩

theorem within (c : Choice m H S T) : assemble c ⊆ S := by
  intro X hX
  obtain ⟨Y,hY⟩ := mem_assemble.mp hX
  exact (mem_choices.mp (c Y).property).1 hY

theorem output_choice (c : Choice m H S T) (Y : ↥T) :
    output m (c Y).val.2 = Y.val := (mem_choices.mp (c Y).property).2.2

def cost (c : Choice m H S T) := ∏ Y, price (c Y).val.1

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Draw
end
