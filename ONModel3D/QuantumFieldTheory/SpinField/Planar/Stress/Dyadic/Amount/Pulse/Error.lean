module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Amount.Pulse.Error.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Amount.Pulse.Error.Integral

/-! The white projection error on an actual block. The masked
innovations are charged to the common bill. The two exterior terms
have one inverse power of the grid resolution after summing rows. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root.Pulse.Error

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
    (hν : IsFreeBoundaryState betaChi ν) (hfar : Far.Estimate ν C)
    (hC : 0 < C) (hM : 0 < M) (hu : 0 < u) (hu' : u ≤ 1)
    (hd : 4 ≤ u * Block.width L)
    (hp : Block.Panel N r ω b j D c L v) (ha : A ⊆ D) (hb : B ⊆ D) (hab : Disjoint A B)
    (hscale : ∀ e, N.length e / N.k ≤ u * Block.width L / 256 ∧
      4 * (N.k:ℝ)^2 ≤ N.length e ∧ N.length e ≤ 3/10 * (Block.width L:ℝ))
    (hamp : ∀ i ∈ D, Block.precision N ν ω b x (j i) ≤ M / boxSum ν (Block.width L))
    (J : Finset Site) :
    let B₀ := Block.width L
    let t := ⌊u * (B₀:ℝ) / 2⌋₊
    let μ := Block.law (Block.center c L v) (5*B₀)
    let S := Block.region c L J
    Cell.defect N ν r ω b j A B c L v J x ≤
      4 * Cost.bill μ S (Cost.position N r ω j A B) (Cost.amplitude N r ω j A B ν b x)
        (Cost.mask N r ω j A B S (u*B₀)) +
      price C u * (B₀:ℝ)^3 * M / boxSum ν B₀ *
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
    div_nonneg (Threshold.boxSum_pos hν t).le (by positivity)
  have h₂ := aggregate
    (X := fun p : Cell.Row N r ω j A × Fin 2 =>
      gain μ (read S) (R p.1.1.val) (X p - Z (p.1.1.val,p.2)))
    (Y := fun p : Cell.Row N r ω j A × Fin 2 =>
      gain μ (read S) (R p.1.1.val) (Z (p.1.1.val,p.2)))
    hC hu hM (Threshold.boxSum_pos hν W) (Nat.cast_pos.mpr N.k_pos) hT hn
    (row_bound hν hfar hC hM hu hu' hd hp ha hb hscale hamp S w)
  refine h₀.trans ?_
  rw [add_assoc]
  exact add_le_add (mul_le_mul_of_nonneg_left h₁ (by norm_num)) h₂

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root.Pulse.Error
end
