module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Gap.Gain
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Window.Local

/-! Test the one-sided forms by any algebra of preparations
preserving the given sector and strictly separated from the belt.
In particular, no spectral assertion about extra sectors is required. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Gap

open Set Metric Filter
open UniqueCFT.Entropy.PulseWord.Algebra
open Refined.Dyadic (step)
open Refined.Surface (State)
open UniqueCFT.Modular.Inclusion (Ground)
open UniqueCFT.Geometry.Wedge (Motion)
open UniqueCFT.Entropy.Pulse (planeNet)
open Refined.Reading (Ordinary)
open Cap.Window (Room ring innerForm outerForm)

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {M : Set ℂ → VonNeumannAlgebra H} {x : H} {U : Motion H}
    {A : VonNeumannAlgebra H} {κ b i o t r s δ q : ℝ} {c : ℂ} {K : Submodule ℂ H}

theorem nonempty (g : Pair M κ c b δ i o) : (ring c i o).Nonempty := by
  have hd : dist (c + b) c = b := by
    rw [dist_eq_norm,add_sub_cancel_left,Complex.norm_real,Real.norm_of_nonneg g.target.positive.le]
  refine ⟨_,mem_ball.mpr (hd.trans_lt g.cuts.upper),fun h => ?_⟩
  exact g.cuts.lower.not_ge (hd.symm.trans_le (mem_closedBall.mp (closure_ball_subset_closedBall h)))

theorem larger {T : Set ℂ} {B : VonNeumannAlgebra H} (h : Room M T B) (ha : B ≤ A) :
    Room M T A :=
  ⟨h.inside.trans ha,h.balls.mono fun _ hs z hz => (hs z hz).trans ha⟩

local notation "P" => placed (planeNet G.net) s
variable [TopologicalSpace.SeparableSpace H]

theorem Sector.affine (d : Sector P G.vacuum U K q)
    (h : State G x s) (hΩ : ‖G.vacuum‖ = 1) (hx : ‖x‖ = 1)
    (ho : Ordinary P x G.vacuum κ) (g : Pair P κ c b δ i o)
    (hv : Read.Dyadic.Detects P G.vacuum) (ht : 0 < t)
    (he : Select.Aligned κ t (ball c b)) (ha : Preserves A K) :
    (∀ r > o, P (ball c r) ≤ A →
      Blend.Affine A G.vacuum (innerForm P G.vacuum κ (step t) c b i o)) ∧
    (∀ r < i, (P (ball c r)).commutant ≤ A →
      Blend.Affine A G.vacuum (outerForm P G.vacuum κ (step t) c b i o)) := by
  have m := h.net.placed h.scale
  obtain ⟨l,hc⟩ := Local.ladder h g
  have hf := Window.paid h hΩ hx ho g
  have w := UniqueCFT.Entropy.PulseWord.Algebra.vacuum hΩ
  have hm (hl : Room P (ring c i o) A) :=
    Window.affine h hΩ hx ho g (Dyadic.tends ht) hl.inside
      (fun _ hz => hl.plan hΩ hv (d.prices m hv hΩ (nonempty g) hl ha) ht g.target.ratio he hz)
  have h₀ := m.planar.matrix ∅ isOpen_empty Bornology.isBounded_empty
  constructor
  · intro r hr hl
    exact Window.form_affine w l hf ((m.planar.isotone (ball_subset_ball hr.le)).trans hl)
      (m.planar.isotone (empty_subset _)) (m.planar.locality (by simp))
      h₀ (hm (larger (Window.inner_room m i c hr) hl))
  intro r hr hl
  refine Window.form_affine w (l.dual w hc) (Local.paid_opposite l.first l.last hΩ hf)
    ((anti (m.planar.isotone (ball_subset_ball hr.le))).trans hl) (m.planar.locality (by simp))
    ?_ h₀ (hm (larger (Window.outer_room m o c hr) hl))
  rw [Apart,VonNeumannAlgebra.commutant_commutant]
  exact m.planar.isotone (empty_subset _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Gap
