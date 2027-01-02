module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Base.Support
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Layout.Domain
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Endcap.Domain.Budget
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Center
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Weak.Family

/-! A translated charge and its marked site use only a polynomial number of letters. Centering the charge leaves that support unchanged. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Paired

open Critical Finset Reference TreeJet WordJet
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Chain.Scale.Report.Gain.Carrier.Balance (crop)
open scoped Classical

variable {A : Type} [Fintype A] {m c j : ℕ} {p z : Site} {S : Finset Site}
    {Q : Model (↥S → A)} {F : (↥S → A) → Direction}

def footprint (j : ℕ) (p z : Site) := insert p (StatisticalMechanics.move z (box (j^2)))

def budget (m c : ℕ) := Lag.Endcap.Domain.budget (TreeJet.Layout.budget m 1) c

theorem enough (m c : ℕ) : TreeJet.Layout.budget m 1 ≤ budget m c :=
  (Nat.le_mul_of_pos_right _ (by decide : 0 < 2)).trans (Nat.le_add_left _ _)

theorem domain_size : Relay.Layout.domain m (c*j) ⊆ box ⌈Real.exp (budget m c*(j:ℝ))⌉₊ :=
  (Relay.Layout.domain_bound (N := 1) le_rfl).trans (Lag.Endcap.Domain.window ..)

theorem footprint_bound (h : 25*width m ≤ j) (p z : Site) :
    j*Entry.cost 1 j + (footprint j p z).card ≤ j^budget m c := by
  have h₀ : 3 ≤ j := by
    have := Stress.Fixed.Construction.Mesh.Root.Block.width_pos m
    omega
  have hj : 1 ≤ j := by omega
  have h₁ : box (j^2) ⊆ Lag.sites j [] := Lag.central _ _
  have h₂ := (card_le_card h₁).trans (Lag.Base.sites_card h₀ (by simp))
  have hv : (footprint j p z).card ≤ j^10+1 := by
    unfold footprint
    refine (card_insert_le ..).trans ?_
    rw [StatisticalMechanics.move,card_map]
    exact Nat.add_le_add_right h₂ _
  refine (Nat.add_le_add_left (hv.trans ?_) _).trans (Entry.paired (enough m c) h)
  have h₃ : 1 ≤ j^10 := one_le_pow₀ hj
  have h₄ : j^10 ≤ Entry.cost 1 j := Nat.pow_le_pow_right hj (by decide)
  exact (Nat.add_le_add h₄ (h₃.trans h₄)).trans
    (by rw [← two_mul]; exact Nat.mul_le_mul_right _ (by omega))

omit [Fintype A] in
theorem local_point (hp : p ∈ S) (g : A → Direction) (z : Site) (j : ℕ) :
    TreeJet.Local (↑(footprint j p z)) (fun a => g (a ⟨p,hp⟩)) :=
  fun _ _ he => congrArg g (he _ (mem_insert_self ..))

theorem local_charge (hv : StatisticalMechanics.move z (box (j^2)) ⊆ S)
    (V : (↥(box (j^2)) → A) → Direction) (hf : TreeJet.Local ↑(footprint j p z) F) :
    TreeJet.Local ↑(footprint j p z) (F * Relay.center Q (V ∘ crop hv)) := by
  intro a b h
  have he : crop hv a = crop hv b := by
    funext i
    apply h
    exact mem_insert_of_mem (mem_map.mpr ⟨i,i.property,rfl⟩)
  simp only [Pi.mul_apply,hf a b h,Relay.center,Function.comp_apply,he]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Paired
end
