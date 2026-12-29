module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Physical.Gain

/-! The alternating physical measurement on an open slit. Each
enlarged half consists exactly of a retained half and one open arm,
up to the two removable end circles. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Physical

open Filter Set
open scoped ENNReal
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep UniqueCFT.Entropy.Pulse
open UniqueCFT.Entropy.PulseWord.Algebra
open UniqueCFT.Geometry.Wedge (Net)
open Price (Shape)

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

def amount (Ω : H) (M : Set ℂ → VonNeumannAlgebra H) (B F G : Set ℂ) :=
  Curve.charge Ω M B (F \ closure G) (G \ closure F)

def measured (Ω : H) (M : Set ℂ → VonNeumannAlgebra H) (F G : Set ℂ) (v : ℝ) :=
  mutualInfo Ω (M (east F v)) (M (west G v)) -
    mutualInfo Ω (M (east (F ∩ G) v)) (M (west G v)) -
    mutualInfo Ω (M (east F v)) (M (west (F ∩ G) v)) +
    mutualInfo Ω (M (east (F ∩ G) v)) (M (west (F ∩ G) v))

variable {Ω : H} {P : Net H} {N : ℕ → ℝ} {S : Finset Sweep.Site → ℝ}
    {F G : Set ℂ} {R r d v : ℝ} {b : Prop}

theorem sliced [TopologicalSpace.SeparableSpace H]
    (h : Curve.PairTransfer S N Ω (planeNet P)) (hΩ : ‖Ω‖ = 1)
    (hm : PlanarLocal (planeNet P)) (hc : ∀ r : ℝ, 0 < r → CircleCover (planeNet P) r)
    (hl : HorizontalRemoval P) (hf : IsOpen F) (hf' : Sweep.Window F)
    (hg : IsOpen G) (hg' : Sweep.Window G)
    (hfg : Facing F G) (hgf : Facing G F)
    (g : Shape R r d b (F \ G) (F ∩ G) (G \ F)) (hv : v ∈ Ioo (0:ℝ) (d*r)) :
    amount Ω (planeNet P) (retain (F ∩ G) v) F G ≠ ⊤ ∧
      (amount Ω (planeNet P) (retain (F ∩ G) v) F G).toReal =
        measured Ω (planeNet P) F G v := by
  have h₁ : planeNet P (east F v) =
      join (planeNet P (east (F ∩ G) v)) (planeNet P (F \ closure G)) :=
    hfg.glue hm.isotone hc hf hf'.bounded hg
      (isOpen_lt continuous_const Complex.continuous_re) fun _ hz =>
        hv.2.trans_le (g.start _ (sdiff_subset_sdiff_right subset_closure hz))
  have h₂ : planeNet P (west G v) =
      join (planeNet P (west (F ∩ G) v)) (planeNet P (G \ closure F)) := by
    rw [inter_comm F G]
    exact hgf.glue hm.isotone hc hg hg'.bounded hf
      (isOpen_lt Complex.continuous_re continuous_const) fun _ hz =>
        (g.finish _ (sdiff_subset_sdiff_right subset_closure hz)).trans_lt (neg_lt_neg hv.2)
  have hd := half_gap F G hv.1
  have hp := h.finite (east_open hf v) (east_window hf' v).bounded
    (west_open hg v) (west_window hg' v).bounded hd
  have h₃ := hm.locality (hd.mono subset_closure subset_closure)
  rw [h₁,h₂] at hp h₃
  rw [amount,Curve.charge,measured,retain_eq hl hm.isotone (hf.inter hg) v,h₁,h₂]
  refine four hΩ
    (hm.matrix _ (east_open (hf.inter hg) v) (east_window g.base v).bounded)
    (hm.matrix _ (west_open (hf.inter hg) v) (west_window g.base v).bounded)
    (hm.matrix _ (hf.sdiff isClosed_closure) (hf'.bounded.subset sdiff_subset))
    (hm.matrix _ (hg.sdiff isClosed_closure) (hg'.bounded.subset sdiff_subset))
    (hm.locality ?_) (hm.locality ?_) h₃ hp
  · exact g.left.symm.mono inter_subset_left (sdiff_subset_sdiff_right subset_closure)
  exact g.right.symm.mono inter_subset_left (sdiff_subset_sdiff_right subset_closure)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Physical
end
