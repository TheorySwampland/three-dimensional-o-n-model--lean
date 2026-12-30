module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Amount.Pulse.Cost.Retained
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Amount.Pulse.Error.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Amount.Pulse.Error
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Undisplaced.Block.Product
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Undisplaced.Residue.Cell
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Undisplaced.Far.Mirror
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Input

/-! The smooth approximation error of a masked table. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Mesh.Root.Pulse.Cost

open Stress Stress.Fixed Stress.Fixed.Construction
open Stress.Fixed.Construction.Mesh Stress.Fixed.Construction.Mesh.Root Stress.Fixed.Construction.Mesh.Root.Pulse
open Stress.Fixed.Construction.Mesh.Root.Pulse.Cost

section

variable {β : ℝ}

open MeasureTheory Filter ProbabilityTheory StatisticalMechanics StatisticalMechanics.FixedCenter.Five
open StatisticalMechanics.LayerBridge.Capacity (splice)
open NonGaussian.Bridge.Prediction (coord continuous_splice coord_cont)
open Scaling.Equator.Window.Bridge
open Posterior.Precision

open Height.Distance

variable {I : Type} (N : Nets) (r : ℕ) (ω : Nets.Sample)
    (j : I → Nets.Label) (A B : Finset I)

variable {N r ω j A B} {x y c : Site} {S : Finset Site} {i : I} {d : ℝ}

open NonGaussian (boxSum)

theorem retained_far {ν : Grid.Law} {C : ℝ} {W : ℕ} (h : Far.Estimate β ν C W)
    (hd : 4 ≤ d) (hw : d ≤ W) (hf : Fine N d) (hfar : ¬ close N r ω j S d i)
    (hx : x ∈ Cell.sites N r ω (j i)) (hy : y ∈ Cell.sites N r ω (j i))
    (hp : x ∈ move c (box (7*W))) (w : Coordinate N r ω j A B → ℝ) (a : Fin 2) :
    let μ := Far.law β (move c (box (20*W)))
    let g := Cost.retained N r ω j A B S d w i
    let t := Cost.scale d
    Far.gain μ S g (Far.field x a) ≤ C * (NonGaussian.boxSum ν t / (t:ℝ)^3) ∧
    Far.gain μ S g (Far.field x a - Far.field y a) ≤
      C * (NonGaussian.boxSum ν t / (t:ℝ)^3) * (‖x-y‖ / t) := by
  have hd' : 0 ≤ d := by linarith
  have ht : Cost.scale d ≤ W :=
    Nat.cast_le.mp ((scale_upper hd').trans ((half_le_self hd').trans hw))
  exact h _ S x y (Cost.scale d) (scale_pos hd) ht (far_box hd' hw hp)
    (far_diameter hd hf hx hy) (far_pins hd' hx hfar) _ _
    (retained_cont N r ω j A B S d w i) (retained_depends hd' hx w) a

end
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Mesh.Root.Pulse.Cost
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Mesh.Root.Pulse.Error

open Stress Stress.Fixed Stress.Fixed.Construction
open Stress.Fixed.Construction.Mesh Stress.Fixed.Construction.Mesh.Root Stress.Fixed.Construction.Mesh.Root.Pulse
open Stress.Fixed.Construction.Mesh.Root.Pulse.Error

section

variable {β : ℝ}

open MeasureTheory ProbabilityTheory Filter
open StatisticalMechanics Critical NonGaussian Posterior
open StatisticalMechanics.LayerBridge.Exterior (read continuous_read)
open StatisticalMechanics.FixedCenter.Five
open NonGaussian.Bridge.Prediction (coord coord_cont)
open Height.Distance
open scoped ProbabilityTheory

local instance : Nonempty (Spin 2) := ⟨exterior 0 0⟩

variable {I : Type} {N : Nets} {ν : Grid.Law} {r L : ℕ} {b : Bool}
    {j : I → Nets.Label} {A B D : Finset I} {c v : Site} {ω : Nets.Sample}
    {x : Profile} {C M u : ℝ}

theorem retained_pair {S : Finset Site} {i : I} {z y : Site} {W : ℕ}
    (hν : Row β ν) (hfar : Far.Estimate β ν C W)
    (hC : 0 < C) (hu : 0 < u) (hu' : u ≤ 1) (hd : 4 ≤ u * (W:ℝ))
    (hf : Cost.Fine N (u*W)) (hl : N.length (j i).1 ≤ W)
    (hz : z ∈ Cell.sites N r ω (j i)) (hy : y ∈ Cell.sites N r ω (j i))
    (hz' : z ∈ move c (box (7*W))) (hy' : y ∈ move c (box (7*W)))
    (w : Cost.Coordinate N r ω j A B → ℝ) (a : Fin 2) :
    let μ := Far.law β (move c (box (20*W)))
    let g := Cost.retained N r ω j A B S (u*W) w i
    let t := Cost.scale (u*W)
    gain μ (LayerBridge.Exterior.read S) g (Far.field z a - Far.field y a) ≤
      C * (boxSum ν t / (t:ℝ)^3) * ((8/u) * (1/(N.k:ℝ))) ∧
    gain μ (LayerBridge.Exterior.read S) g (Far.field y a) ≤ C * (boxSum ν t / (t:ℝ)^3) := by
  intro μ g t
  have hT : 0 ≤ boxSum ν t / (t:ℝ)^3 :=
    div_nonneg (hν.boxSum_pos t).le (by positivity)
  by_cases h : Cost.close N r ω j S (u*W) i
  · dsimp only [g]
    rw [gain_close h, gain_close h]
    exact ⟨by positivity,by positivity⟩
  have hw : u * (W:ℝ) ≤ W := mul_le_of_le_one_left (Nat.cast_nonneg _) hu'
  have hg := Cost.retained_cont N r ω j A B S (u*W) w i
  have ha : Continuous (Far.field z a) := Bridge.Prediction.coord_cont a z
  have hb : Continuous (Far.field y a) := Bridge.Prediction.coord_cont a y
  refine ⟨(gain_le μ S hg (ha.sub hb)).trans ?_,
    (gain_le μ S hg hb).trans (Cost.retained_far hfar hd hw hf h hy hz hy' w a).1⟩
  exact (Cost.retained_far hfar hd hw hf h hz hy hz' w a).2.trans
    (mul_le_mul_of_nonneg_left (Cost.diameter_ratio hu hd hl hz hy) (mul_nonneg hC.le hT))

theorem row_bound
    (hν : Row β ν) (hfar : Far.Estimate β ν C (Block.width L))
    (hC : 0 < C) (hM : 0 < M) (hu : 0 < u) (hu' : u ≤ 1)
    (hd : 4 ≤ u * Block.width L)
    (hp : Block.Panel N r ω b j D c L v) (ha : A ⊆ D) (hb : B ⊆ D)
    (hscale : ∀ e, N.length e / N.k ≤ u * Block.width L / 256 ∧
      4 * (N.k:ℝ)^2 ≤ N.length e ∧ N.length e ≤ 3/10 * (Block.width L:ℝ))
    (hamp : ∀ i ∈ D, Block.precision N ν ω b x (j i) ≤ M / boxSum ν (Block.width L))
    (S : Finset Site) (w : Cost.Coordinate N r ω j A B → ℝ) (p : Cell.Row N r ω j A × Fin 2) :
    let W := Block.width L
    let t := Cost.scale (u*W)
    let μ := Block.law β (Block.center c L v) (5*W)
    let g := Cost.retained N r ω j A B S (u*W) w p.1.1.val
    let X := Cell.white N ν r ω b j A x p
    let Z := constantRow N ν r ω b j x (p.1.1.val,p.2)
    gain μ (LayerBridge.Exterior.read S) g (X - Z) ≤ M / boxSum ν W *
      (C * (boxSum ν t / (t:ℝ)^3) * ((8/u) * (1/(N.k:ℝ)))) ∧
    gain μ (LayerBridge.Exterior.read S) g Z ≤ M / boxSum ν W * (C * (boxSum ν t / (t:ℝ)^3)) := by
  intro W t μ g X Z
  let i := p.1.1.val
  let z := p.1.2.val
  let y := representative N r ω (j i)
  let a := Real.sqrt (Block.precision N ν ω b x (j i))
  have hz : z ∈ Cell.sites N r ω (j i) := p.1.2.property
  have hy : y ∈ Cell.sites N r ω (j i) := representative_mem hz
  have hz' : z ∈ move (Block.center c L v) (box (7*W)) :=
    Cost.position_inside hp ha hb (.inl p.1)
  have hy' : y ∈ move (Block.center c L v) (box (7*W)) :=
    Cost.position_inside hp ha hb (.inl ⟨p.1.1,⟨y,hy⟩⟩)
  have hf : Cost.Fine N (u*W) := fun e => (hscale e).1
  have hl : N.length (j i).1 ≤ W :=
    (hscale (j i).1).2.2.trans (mul_le_of_le_one_left (Nat.cast_nonneg W) (by norm_num))
  have h₀ := retained_pair (S := S) hν hfar hC hu hu' hd hf hl hz hy hz' hy' w p.2
  have hμ : Far.law β (move (Block.center c L v) (box (20*W))) = μ := by
    dsimp only [μ, Block.law, Far.law]
    rw [show 4 * (5 * W) = 20 * W by omega]
  dsimp only at h₀
  rw [hμ] at h₀
  have ha' : a^2 ≤ M / boxSum ν W := by
    rw [show a = Real.sqrt (Block.precision N ν ω b x (j i)) by rfl, Real.sq_sqrt']
    exact max_le (hamp i (ha p.1.1.property)) (div_pos hM (hν.boxSum_pos W)).le
  have hT : 0 ≤ boxSum ν t / (t:ℝ)^3 :=
    div_nonneg (hν.boxSum_pos t).le (by positivity)
  have he : X - Z = fun σ => a * (Far.field z p.2 - Far.field y p.2) σ := by
    funext σ
    exact (mul_sub a (Far.field z p.2 σ) (Far.field y p.2 σ)).symm
  rw [he, gain_scale]
  change _ ∧ gain μ (LayerBridge.Exterior.read S) g (fun σ => a * Far.field y p.2 σ) ≤ _
  rw [gain_scale]
  exact ⟨(mul_le_mul_of_nonneg_left h₀.1 (sq_nonneg a)).trans
    (mul_le_mul_of_nonneg_right ha' (by positivity)),
    (mul_le_mul_of_nonneg_left h₀.2 (sq_nonneg a)).trans
    (mul_le_mul_of_nonneg_right ha' (mul_nonneg hC.le hT))⟩

end

section

variable {β : ℝ}

open MeasureTheory ProbabilityTheory Filter
open StatisticalMechanics Critical NonGaussian Posterior
open StatisticalMechanics.LayerBridge.Exterior (read continuous_read)
open StatisticalMechanics.FixedCenter.Five
open NonGaussian.Bridge.Prediction (coord coord_cont)
open Height.Distance
open scoped ProbabilityTheory

local instance : Nonempty (Spin 2) := ⟨exterior 0 0⟩

variable {I : Type} [Fintype I] {N : Nets} {ν : Grid.Law} {r L : ℕ} {b : Bool}
    {j : I → Nets.Label} {A B D : Finset I} {c v : Site} {ω : Nets.Sample}
    {x : Profile} {C M u : ℝ}

theorem loss
    (hν : Row β ν) (hfar : Far.Estimate β ν C (Block.width L))
    (hC : 0 < C) (hM : 0 < M) (hu : 0 < u) (hu' : u ≤ 1)
    (hd : 4 ≤ u * Block.width L)
    (hp : Block.Panel N r ω b j D c L v) (ha : A ⊆ D) (hb : B ⊆ D) (hab : Disjoint A B)
    (hscale : ∀ e, N.length e / N.k ≤ u * Block.width L / 256 ∧
      4 * (N.k:ℝ)^2 ≤ N.length e ∧ N.length e ≤ 3/10 * (Block.width L:ℝ))
    (hamp : ∀ i ∈ D, Block.precision N ν ω b x (j i) ≤ M / boxSum ν (Block.width L))
    (J : Finset Site) :
    let B₀ := Block.width L
    let t := ⌊u * (B₀:ℝ) / 2⌋₊
    let μ := Block.law β (Block.center c L v) (5*B₀)
    let S := Block.region c L J
    Cell.defect β N ν r ω b j A B c L v J x ≤
      4 * Cost.bill μ S (Cost.position N r ω j A B) (Cost.amplitude N r ω j A B ν b x)
        (Cost.mask N r ω j A B S (u*B₀)) +
      Error.price C u * (B₀:ℝ)^3 * M / boxSum ν B₀ *
        (boxSum ν t / (t:ℝ)^3) * (1 / (N.k:ℝ)) := by
  intro W t μ S
  let y := Cost.position N r ω j A B
  let w := Cost.amplitude N r ω j A B ν b x
  let G := pointReading y w
  let X := Cell.white N ν r ω b j A x
  let Z := constantRow N ν r ω b j x
  let R := Cost.retained N r ω j A B S (u*W) w
  let m := Cost.cut N r ω j A B S (u*W)
  have hw : ∀ i ∈ A, 4 * (N.k:ℝ)^2 ≤ N.length (j i).1 :=
    fun i _ => (hscale (j i).1).2.1
  have hf : ∀ i ∈ A, Cell.Full N r ω (j i) := fun i hi => Cell.full hp i (ha hi)
  have hG : ∀ i, Continuous (G i) := continuous_pointReading y w
  have hX : ∀ p, Continuous (X p) := fun p => hG (.inl p.1,p.2)
  have hZ : ∀ i, Continuous (Z i) := constantRow_cont N ν r ω b j x
  have h₀ := integrated_loss N r ω j A hw hf μ S hG hX hZ m
  have h₁ := left_change μ S y w (Cost.mask N r ω j A B S (u*W))
  have hn := first_rows (Cost.coordinate_card hp ha hb hab)
  have hT : 0 ≤ boxSum ν t / (t:ℝ)^3 :=
    div_nonneg (hν.boxSum_pos t).le (by positivity)
  have h₂ := aggregate
    (X := fun p : Cell.Row N r ω j A × Fin 2 =>
      gain μ (LayerBridge.Exterior.read S) (R p.1.1.val) (X p - Z (p.1.1.val,p.2)))
    (Y := fun p : Cell.Row N r ω j A × Fin 2 =>
      gain μ (LayerBridge.Exterior.read S) (R p.1.1.val) (Z (p.1.1.val,p.2)))
    hC hu hM (hν.boxSum_pos W) (Nat.cast_pos.mpr N.k_pos) hT hn
    (row_bound hν hfar hC hM hu hu' hd hp ha hb hscale hamp S w)
  refine h₀.trans ?_
  rw [add_assoc]
  exact add_le_add (mul_le_mul_of_nonneg_left h₁ (by norm_num)) h₂

end

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Mesh.Root.Pulse.Error
end
