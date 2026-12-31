module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Pencil.Statement
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Bow.Register

/-! The four measured pencil regions yield a single physical conditional charge. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Pencil

open Real Set Metric MeasureTheory Filter
open Latitude (widths belt)
open Loop (patch)
open Bow (Listed Requires)
open UniqueCFT.Modular.Inclusion (Ground)
open UniqueCFT.Entropy.Pulse (planeNet)
open scoped Pointwise ENNReal Topology

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {x : H} {t : ℝ × ℝ → ℝ} {a r C l θ : ℝ} {n : ℕ}

def fee (G : Ground H) (x : H) (a r : ℝ) :=
  Slice.arm (planeNet G.net) x (left a r) (top a r)

theorem scale (G : Ground H) (x : H) {z : ℝ × ℝ} (hz : z ∈ patch) (a : ℝ) :
    Slice.arm (Table.net G z) x (V left a z) (V top a z) = fee G x a z.2 := by
  have ho := (orbit_pos hz).ne'
  rw [Slice.arm,fee,Slice.arm,V,V,← smul_set_inter₀ (inv_ne_zero ho),
    closure_smul₀' (inv_ne_zero ho),← smul_set_sdiff₀ (inv_ne_zero ho)]
  have hs (X : Set ℂ) : Table.net G z ((orbit z)⁻¹ • X) = planeNet G.net X := by
    change planeNet G.net (orbit z • (orbit z)⁻¹ • X) = _
    rw [smul_inv_smul₀ ho]
  rw [hs,hs,hs]

theorem four_regions {z : ℝ × ℝ} (hz : z ∈ patch) (a : ℝ) :
    V left a z ∩ V top a z = V base a z ∧ V left a z ∪ V top a z = V wide a z := by
  unfold V
  rw [← smul_set_inter₀ (inv_ne_zero (orbit_pos hz).ne'),← smul_set_union,common,unites]
  exact ⟨rfl,rfl⟩

def Registered (t : ℝ × ℝ → ℝ) (a : ℝ) :=
  Listed t (V base a) ∧ Listed t (V left a) ∧ Listed t (V top a) ∧ Listed t (V wide a)

theorem requires (a : ℝ) : Requires (fun t => Registered t a) :=
  (Requires.listed _).and ((Requires.listed _).and ((Requires.listed _).and (Requires.listed _)))

theorem Shape.readable (h : Shape n C l a θ) (hd : Registered t a)
    (ha : 0 < a) (hθ : θ ∈ belt) (hr : r ∈ widths) :
    Slice.Readable (Loop.Ratio.radius (θ,r)) (t (θ,r)) (V left a (θ,r)) (V top a (θ,r)) := by
  have hz : (θ,r) ∈ patch := ⟨hθ,hr⟩
  obtain ⟨hb,hL⟩ := h.first.motion.shape r hr
  obtain ⟨ht,hw⟩ := h.last.motion.shape r hr
  obtain ⟨h₁,h₂⟩ := four_regions hz a
  rw [Slice.Readable,h₁,h₂]
  exact ⟨hd.2.1 _ hz (hL.covers ha),hd.2.2.1 _ hz (ht.covers ha),
    hd.1 _ hz (hb.covers ha),hd.2.2.2 _ hz (hw.covers ha)⟩

theorem Shape.measured (h : Shape n C l a θ) (hd : Registered t a)
    (ha : 0 < a) (hθ : θ ∈ belt) (hs : Slice.Separated G x t) :
    ∀ᵐ r : ℝ ∂volume.restrict widths, fee G x a r ≠ ⊤ ∧
      let F := Slice.entropy G x t (θ,r)
      F (V left a (θ,r)) + F (V top a (θ,r)) - F (V wide a (θ,r)) - F (V base a (θ,r)) =
        (fee G x a r).toReal - (fee G G.vacuum a r).toReal := by
  have hv := hs θ hθ widths Subset.rfl _ _ h.moves h.moves' h.gap
    (fun _ hr => h.readable hd ha hθ hr)
  filter_upwards [ae_restrict_mem (show MeasurableSet widths from measurableSet_Ioo),
    ae_restrict_of_ae hv] with r hr hm
  have hz : (θ,r) ∈ patch := ⟨hθ,hr⟩
  obtain ⟨h₁,h₂⟩ := four_regions hz a
  obtain ⟨hx,_,he⟩ := hm hr
  rw [Bow.defect,h₁,h₂,scale _ _ hz,scale _ _ hz] at he
  rw [scale _ _ hz] at hx
  exact ⟨hx,he⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Pencil
