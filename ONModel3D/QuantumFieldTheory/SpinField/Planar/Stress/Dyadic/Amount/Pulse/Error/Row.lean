module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Amount.Pulse.Error.Basic
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Amount.Pulse.Cost.Retained
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Amount.Pulse.Cost.Center
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold.Growth

/-! Each nonempty sensor cell is assigned a single comparison site.
Near exact pins the masked posterior equals the pinned law. Away from
the pins the comparison uses the two exterior prediction estimates,
once for the representative and once for the increment. -/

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

variable {I : Type} {N : Nets} {ν : Grid.Law} {r L : ℕ} {b : Bool}
    {j : I → Nets.Label} {A B D : Finset I} {c v : Site} {ω : Nets.Sample}
    {x : Profile} {C M u : ℝ}

open scoped Classical in
def representative (N : Nets) (r : ℕ) (ω : Nets.Sample) (q : Nets.Label) : Site :=
  if h : (Cell.sites N r ω q).Nonempty then h.choose else 0

theorem representative_mem {q : Nets.Label} {z : Site} (hz : z ∈ Cell.sites N r ω q) :
    representative N r ω q ∈ Cell.sites N r ω q := by
  have h : (Cell.sites N r ω q).Nonempty := ⟨z,hz⟩
  rw [representative, dite_eq_left h]
  exact h.choose_spec

def constantRow (N : Nets) (ν : Grid.Law) (r : ℕ) (ω : Nets.Sample) (b : Bool)
    (j : I → Nets.Label) (x : Profile) (p : I × Fin 2) : Observable :=
  fun σ => Real.sqrt (Block.precision N ν ω b x (j p.1)) *
    Far.field (representative N r ω (j p.1)) p.2 σ

theorem constantRow_cont (N : Nets) (ν : Grid.Law) (r : ℕ) (ω : Nets.Sample) (b : Bool)
    (j : I → Nets.Label) (x : Profile) (p : I × Fin 2) :
    Continuous (constantRow N ν r ω b j x p) :=
  continuous_const.mul (coord_cont p.2 (representative N r ω (j p.1)))

theorem gain_close {S : Finset Site} {d : ℝ} {i : I} (h : Cost.close N r ω j S d i)
    (w : Cost.Coordinate N r ω j A B → ℝ) (μ : Grid.Law) (X : Observable) :
    gain μ (read S) (Cost.retained N r ω j A B S d w i) X = 0 := by
  simp [gain, Pulse.price, shiftMean, Cost.mean_retained_close h]

theorem gain_le {K : Type} [Fintype K] {g : K → Observable}
    {X : Observable} (μ : Grid.Law) (S : Finset Site)
    (hg : ∀ k, Continuous (g k)) (hX : Continuous X) :
    gain μ (read S) g X ≤ Far.gain μ S g X :=
  Cost.centered_le μ S hg hX

theorem retained_pair {S : Finset Site} {i : I} {z y : Site} {W : ℕ}
    (hν : IsFreeBoundaryState betaChi ν) (hfar : Far.Estimate ν C)
    (hC : 0 < C) (hu : 0 < u) (hu' : u ≤ 1) (hd : 4 ≤ u * (W:ℝ))
    (hf : Cost.Fine N (u*W)) (hl : N.length (j i).1 ≤ W)
    (hz : z ∈ Cell.sites N r ω (j i)) (hy : y ∈ Cell.sites N r ω (j i))
    (hz' : z ∈ move c (box (7*W))) (hy' : y ∈ move c (box (7*W)))
    (w : Cost.Coordinate N r ω j A B → ℝ) (a : Fin 2) :
    let μ := Far.law (move c (box (20*W)))
    let g := Cost.retained N r ω j A B S (u*W) w i
    let t := Cost.scale (u*W)
    gain μ (read S) g (Far.field z a - Far.field y a) ≤
      C * (boxSum ν t / (t:ℝ)^3) * ((8/u) * (1/(N.k:ℝ))) ∧
    gain μ (read S) g (Far.field y a) ≤ C * (boxSum ν t / (t:ℝ)^3) := by
  intro μ g t
  have hT : 0 ≤ boxSum ν t / (t:ℝ)^3 :=
    div_nonneg (Threshold.boxSum_pos hν t).le (by positivity)
  by_cases h : Cost.close N r ω j S (u*W) i
  · dsimp only [g]
    rw [gain_close h, gain_close h]
    exact ⟨by positivity,by positivity⟩
  have hw : u * (W:ℝ) ≤ W := mul_le_of_le_one_left (Nat.cast_nonneg _) hu'
  have hg := Cost.retained_cont N r ω j A B S (u*W) w i
  have ha : Continuous (Far.field z a) := coord_cont a z
  have hb : Continuous (Far.field y a) := coord_cont a y
  refine ⟨(gain_le μ S hg (ha.sub hb)).trans ?_,
    (gain_le μ S hg hb).trans (Cost.retained_far hfar hd hw hf h hy hz hy' w a).1⟩
  exact (Cost.retained_far hfar hd hw hf h hz hy hz' w a).2.trans
    (mul_le_mul_of_nonneg_left (Cost.diameter_ratio hu hd hl hz hy) (mul_nonneg hC.le hT))

theorem row_bound
    (hν : IsFreeBoundaryState betaChi ν) (hfar : Far.Estimate ν C)
    (hC : 0 < C) (hM : 0 < M) (hu : 0 < u) (hu' : u ≤ 1)
    (hd : 4 ≤ u * Block.width L)
    (hp : Block.Panel N r ω b j D c L v) (ha : A ⊆ D) (hb : B ⊆ D)
    (hscale : ∀ e, N.length e / N.k ≤ u * Block.width L / 256 ∧
      4 * (N.k:ℝ)^2 ≤ N.length e ∧ N.length e ≤ 3/10 * (Block.width L:ℝ))
    (hamp : ∀ i ∈ D, Block.precision N ν ω b x (j i) ≤ M / boxSum ν (Block.width L))
    (S : Finset Site) (w : Cost.Coordinate N r ω j A B → ℝ) (p : Cell.Row N r ω j A × Fin 2) :
    let W := Block.width L
    let t := Cost.scale (u*W)
    let μ := Block.law (Block.center c L v) (5*W)
    let g := Cost.retained N r ω j A B S (u*W) w p.1.1.val
    let X := Cell.white N ν r ω b j A x p
    let Z := constantRow N ν r ω b j x (p.1.1.val,p.2)
    gain μ (read S) g (X - Z) ≤ M / boxSum ν W *
      (C * (boxSum ν t / (t:ℝ)^3) * ((8/u) * (1/(N.k:ℝ)))) ∧
    gain μ (read S) g Z ≤ M / boxSum ν W * (C * (boxSum ν t / (t:ℝ)^3)) := by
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
  have hμ : Far.law (move (Block.center c L v) (box (20*W))) = μ := by
    dsimp only [μ, Block.law, Far.law]
    rw [show 4 * (5 * W) = 20 * W by omega]
  dsimp only at h₀
  rw [hμ] at h₀
  have ha' : a^2 ≤ M / boxSum ν W := by
    rw [show a = Real.sqrt (Block.precision N ν ω b x (j i)) by rfl, Real.sq_sqrt']
    exact max_le (hamp i (ha p.1.1.property)) (div_pos hM (Threshold.boxSum_pos hν W)).le
  have hT : 0 ≤ boxSum ν t / (t:ℝ)^3 :=
    div_nonneg (Threshold.boxSum_pos hν t).le (by positivity)
  have he : X - Z = fun σ => a * (Far.field z p.2 - Far.field y p.2) σ := by
    funext σ
    exact (mul_sub a (Far.field z p.2 σ) (Far.field y p.2 σ)).symm
  rw [he, gain_scale]
  change _ ∧ gain μ (read S) g (fun σ => a * Far.field y p.2 σ) ≤ _
  rw [gain_scale]
  exact ⟨(mul_le_mul_of_nonneg_left h₀.1 (sq_nonneg a)).trans
    (mul_le_mul_of_nonneg_right ha' (by positivity)),
    (mul_le_mul_of_nonneg_left h₀.2 (sq_nonneg a)).trans
    (mul_le_mul_of_nonneg_right ha' (mul_nonneg hC.le hT))⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root.Pulse.Error
end
