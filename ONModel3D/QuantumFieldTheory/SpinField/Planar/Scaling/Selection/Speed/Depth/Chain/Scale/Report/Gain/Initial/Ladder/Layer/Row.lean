module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Ladder.Layer.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Letter.White.Defect
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Amount.Pulse.Error.Row

/-! Prediction gains for nearby rows of overlapping tables, and the total
loss of the projection to constant directions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Ladder

open MeasureTheory Filter Finset StatisticalMechanics Critical NonGaussian
open Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Mesh Stress.Fixed.Construction.Mesh.Root
open Equator.Window
open Recovery.Letter
open Recovery.Letter.White hiding Test
open scoped ENNReal Classical
open Pulse Posterior
open StatisticalMechanics.LayerBridge.Exterior (read)
open NonGaussian.Bridge.Prediction (coord_cont)
open Posterior.Precision (integral_post)

local instance : Nonempty (Spin 2) := ⟨exterior 0 0⟩

variable {I : Type} [Fintype I] {C : I → Finset Site} {A B : Finset I} {i : I}
    {ν : Grid.Law} {c v : Site} {k L : ℕ} {u K M d : ℝ} {w : I → ℝ} {Y : Bool → Ramp.Panel}
    (h : Layered ν M d c L v C A B w Y)

include h

theorem Layered.diameter (hu : d ≤ u/128) (i : I) (x : Site) (hx : x ∈ C i)
    (z : Site) (hz : z ∈ C i) :
    ‖x-z‖ ≤ u * Block.width L / 128 :=
  (h.small i x hx z hz).trans ((mul_le_mul_of_nonneg_right hu (Nat.cast_nonneg _)).trans_eq
    (by ring))

theorem Layered.ratio (hu : 0 < u) (hd : 4 ≤ u * Block.width L)
    (hk : d ≤ 1 / (k:ℝ)) {x y : Site} (hx : x ∈ C i) (hy : y ∈ C i) :
    ‖x-y‖ / (Cost.scale (u * Block.width L) : ℝ) ≤ (8/u) * (1/(k:ℝ)) := by
  have hs : 0 < (Cost.scale (u * Block.width L) : ℝ) := Nat.cast_pos.mpr (Cost.scale_pos hd)
  refine (div_le_iff₀ hs).mpr ((h.small i _ hx _ hy).trans ?_)
  have hh := mul_le_mul_of_nonneg_right hk (Nat.cast_nonneg (α := ℝ) (Block.width L))
  have hl := Cost.scale_lower hd
  refine hh.trans ?_
  rw [mul_comm (8/u), mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [div_mul_eq_mul_div,le_div_iff₀ hu, mul_comm (Block.width L : ℝ)]
  linarith only [hl, hs]

theorem Layered.retained_pair (hν : IsFreeBoundaryState betaChi ν)
    (hf : Far.Estimate ν K) (hK : 0 < K) (hu : 0 < u) (hu' : u ≤ 1)
    (hd : 4 ≤ u * Block.width L) (hs : d ≤ u/128) (hk : d ≤ 1 / (k:ℝ))
    {x y : Site} (hx : x ∈ C i) (hy : y ∈ C i) (S : Finset Site) (a : Fin 2) :
    let W := Block.width L
    let μ := Far.law (move (Block.center c L v) (box (20*W)))
    let g := retained C A B S (u*W) w i
    let t := Cost.scale (u*W)
    gain μ (read S) g (Far.field x a - Far.field y a) ≤
      K * (boxSum ν t / (t:ℝ)^3) * ((8/u) * (1/(k:ℝ))) ∧
    gain μ (read S) g (Far.field y a) ≤ K * (boxSum ν t / (t:ℝ)^3) := by
  intro W μ g t
  have hT : 0 ≤ boxSum ν t / (t:ℝ)^3 :=
    div_nonneg (Threshold.boxSum_pos hν t).le (by positivity)
  by_cases he : close C S (u * W) i
  · dsimp only [g]
    rw [gain_close A B he, gain_close A B he]
    exact ⟨by positivity,by positivity⟩
  have hv : 0 ≤ u * (W:ℝ) := by positivity
  have hw : u * (W:ℝ) ≤ W := mul_le_of_le_one_left (Nat.cast_nonneg _) hu'
  have hg := retained_cont C A B S (u*W) w i
  have h₀ (z : Site) (hz : z ∈ C i) (r : Site) (hr : r ∈ C i) :=
    hf (move (Block.center c L v) (box (20*W))) S z r t (Cost.scale_pos hd)
      (Cost.far_box hv hw (Block.Band.ball_subset_domain (by decide : 3 ≤ 4) (h.cover i hz)))
      (le_trans (h.diameter hs i z hz r hr) (by
        dsimp only [t, W]
        linarith only [Cost.scale_lower hd]))
      (far_pins hv hz he) _ g hg (retained_depends hv hz w) a
  have ha : Continuous (Far.field x a) := coord_cont a x
  have hb : Continuous (Far.field y a) := coord_cont a y
  refine ⟨(Pulse.Error.gain_le μ S hg (ha.sub hb)).trans ?_,
    (Pulse.Error.gain_le μ S hg hb).trans (h₀ y hy x hx).1⟩
  exact (h₀ x hx y hy).2.trans
    (mul_le_mul_of_nonneg_left (h.ratio hu hd hk hx hy) (mul_nonneg hK.le hT))

theorem Layered.row_bound (hν : IsFreeBoundaryState betaChi ν)
    (hf : Far.Estimate ν K) (hK : 0 < K) (hu : 0 < u) (hu' : u ≤ 1)
    (hd : 4 ≤ u * Block.width L) (hs : d ≤ u/128) (hk : d ≤ 1 / (k:ℝ))
    (S : Finset Site) (p : Row C A × Fin 2) :
    let W := Block.width L
    let t := Cost.scale (u*W)
    let μ := Block.law (Block.center c L v) (5*W)
    let g := retained C A B S (u*W) w p.1.1.val
    let X := point C A w p
    let Z := anchor C w (p.1.1.val,p.2)
    gain μ (read S) g (X - Z) ≤ M / boxSum ν W *
      (K * (boxSum ν t / (t:ℝ)^3) * ((8/u) * (1/(k:ℝ)))) ∧
    gain μ (read S) g Z ≤ M / boxSum ν W * (K * (boxSum ν t / (t:ℝ)^3)) := by
  intro W t μ g X Z
  let i := p.1.1.val
  let x := p.1.2.val
  let y := representative C i
  have hx : x ∈ C i := p.1.2.property
  have hy : y ∈ C i := representative_mem hx
  have h₀ := h.retained_pair hν hf hK hu hu' hd hs hk hx hy S p.2
  have hμ : Far.law (move (Block.center c L v) (box (20*W))) = μ := by
    dsimp only [μ, Block.law, Far.law]
    rw [show 4 * (5 * W) = 20 * W by omega]
  dsimp only at h₀
  rw [hμ] at h₀
  have hT : 0 ≤ boxSum ν t / (t:ℝ)^3 :=
    div_nonneg (Threshold.boxSum_pos hν t).le (by positivity)
  have he : X - Z = fun σ => w i * (Far.field x p.2 - Far.field y p.2) σ :=
    funext fun σ => (mul_sub (w i) (Far.field x p.2 σ) (Far.field y p.2 σ)).symm
  rw [he, Error.gain_scale]
  change _ ∧ gain μ (read S) g (fun σ => w i * Far.field y p.2 σ) ≤ _
  rw [Error.gain_scale]
  exact ⟨(mul_le_mul_of_nonneg_left h₀.1 (sq_nonneg _)).trans
    (mul_le_mul_of_nonneg_right (h.bound i) (by positivity)),
    (mul_le_mul_of_nonneg_left h₀.2 (sq_nonneg _)).trans
    (mul_le_mul_of_nonneg_right (h.bound i) (mul_nonneg hK.le hT))⟩

theorem Layered.defect_bound (hν : IsFreeBoundaryState betaChi ν)
    (hf : Far.Estimate ν K) (hK : 0 < K) (hM : 0 < M)
    (hu : 0 < u) (hu' : u ≤ 1) (hk₀ : 0 < k) (hd : 4 ≤ u * Block.width L)
    (hs : d ≤ u/128) (hk : d ≤ 1 / (k:ℝ)) (S : Finset Site) :
    let W := Block.width L
    let t := Cost.scale (u * W)
    let μ := Block.law (Block.center c L v) (5*W)
    difference μ S (both C A B w) (point C A w) (matrix C A) ≤
      4 * Cost.bill μ S (position C A B) (amplitude C A B w) (mask C A B S (u*W)) +
      Error.price K u * (W:ℝ)^3 * M / boxSum ν W *
        (boxSum ν t / (t:ℝ)^3) * (1 / (k:ℝ)) := by
  intro W t μ
  let G := both C A B w
  let X := point C A w
  let Z := anchor C w
  let R := retained C A B S (u*W) w
  have hG : ∀ i, Continuous (G i) := continuous_pointReading _ _
  have hX : ∀ p, Continuous (X p) := continuous_pointReading _ _
  have h₀ := integrated_loss C A k μ S hG hX (continuous_anchor C w) (cut C A B S (u*W))
  have h₁ := Error.left_change μ S (position C A B) (amplitude C A B w) (mask C A B S (u*W))
  have hn := Error.first_rows h.coordinate_card
  have hT : 0 ≤ boxSum ν t / (t:ℝ)^3 :=
    div_nonneg (Threshold.boxSum_pos hν t).le (by positivity)
  have h₂ := Error.aggregate
    (X := fun p : Row C A × Fin 2 =>
      gain μ (read S) (R p.1.1.val) (X p - Z (p.1.1.val,p.2)))
    (Y := fun p : Row C A × Fin 2 =>
      gain μ (read S) (R p.1.1.val) (Z (p.1.1.val,p.2)))
    hK hu hM (Threshold.boxSum_pos hν W) (Nat.cast_pos.mpr hk₀) hT hn
    (h.row_bound hν hf hK hu hu' hd hs hk S)
  refine h₀.trans ?_
  rw [add_assoc]
  exact add_le_add (mul_le_mul_of_nonneg_left h₁ (by norm_num)) h₂

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Ladder
end
