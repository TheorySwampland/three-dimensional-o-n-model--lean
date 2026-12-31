module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Register.Component

/-! Choose one connected component for each occupied parent support, retaining the input indices. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Packet

open Reference Finset
open Acceleration.Register
open Vacuum (blocks cover)
open scoped Classical Topology


variable {m : ℕ} {H r u δ : ℝ} {S P D T : Finset (Finset Site)}
    {C : Finset (Finset (Finset Site))} {Y : Finset Site}

def choices (m : ℕ) (H : ℝ) (S : Finset (Finset Site)) (Y : Finset Site) :=
  S.powerset.filter fun D => Cluster m H D ∧ output m D = Y

def packets (H : ℝ) (S : Finset (Finset Site)) := S.powerset.filter (Acceleration.Register.Packet H)

theorem mem_choices : D ∈ choices m H S Y ↔ D ⊆ S ∧ Cluster m H D ∧ output m D = Y := by
  rw [choices,mem_filter,mem_powerset]

theorem mem_packets : D ∈ packets H S ↔ D ⊆ S ∧ Acceleration.Register.Packet H D := by
  rw [packets,mem_filter,mem_powerset]

abbrev Choice (m : ℕ) (H : ℝ) (S T : Finset (Finset Site)) :=
  ∀ Y : ↥T, ↥(choices m H S Y.val)

def ensemble (c : Choice m H S T) := T.attach.image fun Y => (c Y).val

def assemble (c : Choice m H S T) := cover (ensemble c)

theorem mem_ensemble {c : Choice m H S T} : D ∈ ensemble c ↔ ∃ Y, (c Y).val = D := by
  simp only [ensemble,mem_image,mem_attach,true_and]

theorem mem_assemble {c : Choice m H S T} :
    Y ∈ assemble c ↔ ∃ Z, Y ∈ (c Z).val := by
  rw [assemble,mem_cover]
  constructor
  · rintro ⟨D,hD,hY⟩
    obtain ⟨Z,rfl⟩ := mem_ensemble.mp hD
    exact ⟨Z,hY⟩
  rintro ⟨Z,hY⟩
  exact ⟨_,mem_ensemble.mpr ⟨Z,rfl⟩,hY⟩

theorem within (c : Choice m H S T) : assemble c ⊆ S := by
  intro Y hY
  obtain ⟨Z,hZ⟩ := mem_assemble.mp hY
  exact (mem_choices.mp (c Z).property).1 hZ

theorem output_choice (c : Choice m H S T) (Y : ↥T) :
    output m (c Y).val = Y.val := (mem_choices.mp (c Y).property).2.2

theorem outputs (c : Choice m H S T) : (ensemble c).image (output m) = T := by
  ext Y
  constructor
  · intro hY
    obtain ⟨D,hD,rfl⟩ := mem_image.mp hY
    obtain ⟨Z,rfl⟩ := mem_ensemble.mp hD
    rw [output_choice c]
    exact Z.property
  intro hY
  exact mem_image.mpr ⟨_,mem_ensemble.mpr ⟨⟨Y,hY⟩,rfl⟩,output_choice c _⟩

theorem components (c : Choice m H S T) (h : (blocks (lattice H)).Allowed T) :
    Components m H (ensemble c) := by
  constructor
  · intro D hD
    obtain ⟨Y,rfl⟩ := mem_ensemble.mp hD
    exact (mem_choices.mp (c Y).property).2.1
  intro D hD E hE hn
  obtain ⟨Y,rfl⟩ := mem_ensemble.mp hD
  obtain ⟨Z,rfl⟩ := mem_ensemble.mp hE
  rw [output_choice c,output_choice c]
  by_contra he
  have hh : Y = Z := Subtype.ext (h _ Y.property _ Z.property (.inr he))
  exact hn (congrArg (fun y => (c y).val) hh)

theorem choice_unique {c d : Choice m H S T} (h : ensemble c = ensemble d) : c = d := by
  funext Y
  have hx : (c Y).val ∈ ensemble d := h ▸ (mem_ensemble.mpr ⟨Y,rfl⟩ : (c Y).val ∈ ensemble c)
  obtain ⟨Z,hZ⟩ := mem_ensemble.mp hx
  have hh := congrArg (output m) hZ
  rw [output_choice,output_choice] at hh
  have hy : Z = Y := Subtype.ext hh
  exact Subtype.ext (by rwa [hy,eq_comm] at hZ)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Packet
end
