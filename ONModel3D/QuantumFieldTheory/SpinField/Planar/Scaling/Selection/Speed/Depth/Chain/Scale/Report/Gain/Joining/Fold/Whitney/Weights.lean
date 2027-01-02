module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Whitney.Common
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Whitney.ReadingPrice

/-! Take one mask at one depth before comparing the two weighted expansions. The price of the graph load changes the requested precision and leaves the common depth free. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Whitney

set_option maxHeartbeats 1400000

open Filter Asymptotics Meet Meet.Weight Finset Network
open Selection.Path Selection.Path.Series
open WordJet PowerSeries
open scoped Topology

variable {X κ : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    {l : Filter ℕ} {w A : ℕ → ℝ} {N : ℕ → ℕ} {d : ℕ → X}
    {F : Flow.Frame κ} {p : ℕ → ℕ → F.Tone → X → Direction}
    {u : ℕ → ℕ → FormalMultilinearSeries ℝ X (Table.Map F.Tone)}
    {z : ℕ → Table.Map F.Tone}
    {R : ℕ → F.Tone → ℝ} {G : Arm.Rate} {C H β : ℝ}

open Magnetic.Word.Layer (load chart)

omit [FiniteDimensional ℝ X] in
theorem projected (F : Flow.Frame κ) (w : ℕ → ℝ)
    (u : ℕ → ℕ → FormalMultilinearSeries ℝ X (Table.Map F.Tone)) (B D s m : ℕ) (x : X) :
    ((chart F).layer w u B D s).partialSum (m+1) x =
      (chart F).mask (B*Meet.window w s) ((u s (depth w D s)).partialSum (m+1) x) := by
  simp only [Space.layer,Space.cut,FormalMultilinearSeries.partialSum,
    ContinuousLinearMap.compFormalMultilinearSeries_apply',map_sum]

theorem Graphs.values (h : Graphs l w d F p) (hw : PositiveScale l w)
    (hF : 1 ≤ F.cost) (hβ : 0 ≤ β) (hC : 1 ≤ C)
    (hv : Layer.Matches l (chart F) A N (Layer.weigh F β (Arm.layers p)) u C)
    (hg : ∀ᶠ s in l, ∀ t, F.size t ≤ A s →
      ∀ j ∈ Icc (Meet.Weight.start C (F.size t)) (N s), Arm.Graded (p s j t))
    (ht : Tendsto (fun s => s+1) l l) (hr : Room l w A N)
    (hr' : Room l w (fun s => A (s+1)) (fun s => N (s+1))) :
    Values l w d ((chart F).layer w u) ((chart F).layer w (fun s => u (s+1))) := by
  intro B M
  obtain ⟨L,hL⟩ := weight_price hw hF hβ B M
  filter_upwards [h B L,read_terms hw hC hv hg tendsto_id hr B,read_terms hw hC hv hg ht hr' B]
    with D hd hs ht'
  filter_upwards [hd 1 one_pos] with m hm
  filter_upwards [hL,hw.pos,hm,hs m,ht' m] with s he hp hs h₁ h₂ y hy
  rw [projected,projected,← map_sub]
  refine (chart F).mask_bound (pow_nonneg hp.le _) fun t ht => ?_
  simp only [id_eq] at h₁
  rw [map_sub,h₂ t ht,h₁ t ht,Real.norm_eq_abs,← mul_sub,abs_mul,
    abs_of_pos (inv_pos.mpr (Layer.load_pos ..)),abs_sub_comm]
  exact (mul_le_mul_of_nonneg_left (hs t ht y (by rwa [one_mul]))
    (inv_pos.mpr (Layer.load_pos ..)).le).trans (he t ht)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Whitney
end
