module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Letter.White.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Letter.White.Integral

/-! # Total projection loss on the true finite block -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Letter.White

open MeasureTheory Filter Finset StatisticalMechanics Critical NonGaussian
open Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Mesh Stress.Fixed.Construction.Mesh.Root
open Scaling.Equator.Window
open scoped ENNReal Classical

open Pulse
open StatisticalMechanics.LayerBridge.Exterior (read)

local instance : Nonempty (Spin 2) := ⟨exterior 0 0⟩

variable {I : Type} [Fintype I] {C : I → Finset Site} {A B : Finset I}
    {ν : Grid.Law} {c v : Site} {k L : ℕ} {u K M d : ℝ}
    {w : I → ℝ} {Y : Bool → Ramp.Panel} (h : Test ν M d c L v C A B w Y)

include h

theorem Test.row_bound (hν : IsFreeBoundaryState betaChi ν)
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


theorem Test.defect_bound (hν : IsFreeBoundaryState betaChi ν)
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

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Letter.White
end
