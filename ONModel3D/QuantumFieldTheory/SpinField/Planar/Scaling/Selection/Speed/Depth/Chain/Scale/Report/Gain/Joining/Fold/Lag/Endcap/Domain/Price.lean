module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Endcap.Domain.Budget
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Layout.Domain
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Weak.Passage

/-! Transfer, stable sparse moments and the full table price at the original negative layer, uniformly in the larger spatial domain. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Endcap.Domain

open Critical Filter Finset Real Reference WordJet TreeJet
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open scoped Classical Topology

variable {A X : Type} [Fintype A] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {m B C j k N : ℕ} {K : Channel (width m) A} {S : Finset Site}
    {l : Filter ℕ} {T : ℕ → ℕ} {U : ℤ → Expansion ℕ A X}
    {r δ η α : ℝ} {Q : Model (↥S → A)}

theorem transferable (h : Production l T K U) (hC : 1 ≤ C)
    (B k : ℕ) (ha : 0 < α) (hd : 0 < δ) (hd' : δ ≤ 1/2) (M : ℝ) :
    ∀ᶠ a in late l T, ∀ h : Baseline U a.1 (-(a.2:ℤ)), ∀ x : X, ‖x‖ ≤ 1 →
      ∀ S, Transferable K B (C*a.2) k (Arm.test α k a.2) δ (exp (-M*a.2)) (table h S x) := by
  filter_upwards [h.transferable (budget B C) k ha hd hd' M,late_high.eventually_ge_atTop C]
    with a ht hj hb x hx S
  exact transfer hC hj (ht hb x hx S)

theorem stable (h : Production l T K U) (hC : 1 ≤ C)
    (B k : ℕ) (ha : 0 < α) (hd : 0 < δ) (M : ℝ) :
    ∀ᶠ a in late l T, ∀ h : Baseline U a.1 (-(a.2:ℤ)), ∀ x : X, ‖x‖ ≤ 1 →
      ∀ S ⊆ box ⌈exp (B*((C*a.2:ℕ):ℝ))⌉₊,
      StableLaw K B (C*a.2) k (Arm.test α k a.2) δ (exp (-M*a.2)) (table h S x) := by
  filter_upwards [h.stable (budget B C) k ha hd M,late_high.eventually_ge_atTop C]
    with a hs hj hb x hx S hS
  exact stability hC hj (hs hb x hx S (hS.trans (window ..)))

theorem broad (h : Production l T K U) (C k : ℕ) :
    ∃ M > (0:ℝ), ∀ᶠ z : ℕ × ℕ in late l T, ∀ hE : Baseline U z.1 (-(z.2:ℤ)),
      ∀ x : X, ‖x‖ ≤ 1 →
      (table hE (Relay.Layout.domain m (C*z.2)) x).price (Kernel.reveal id) k 2 ≤ exp (M*z.2) := by
  obtain ⟨M,hM,hb⟩ := h.broad k 2 (budget (TreeJet.Layout.budget m 1) C)
  refine ⟨M,hM,?_⟩
  filter_upwards [later_iff.mpr hb] with z hz hE x hx
  rw [table_price]
  exact hz x hx _ ((Relay.Layout.domain_bound le_rfl).trans (window ..)) _
    (Kernel.reveal id).privateLaw

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Endcap.Domain
end
