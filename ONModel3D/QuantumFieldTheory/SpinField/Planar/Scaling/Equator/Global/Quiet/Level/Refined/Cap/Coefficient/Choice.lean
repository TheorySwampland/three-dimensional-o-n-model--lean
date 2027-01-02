module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Coefficient.Heights
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Stabilizer.Similar.Choice
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FunProp

/-! Choose matching annular cuts in two affine charts. The enclosing ratio may simultaneously be required to belong to any prescribed left neighborhood of one. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Coefficient

open Filter Set Metric
open Loop.Time
open UniqueCFT.Modular.Inclusion (Ground)
open UniqueCFT.Entropy.Pulse (planeNet)
open Twist
open Refined.Cell (envelope chartRadius InteriorExact)
open scoped Topology Pointwise
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : Set ℂ → VonNeumannAlgebra H} {G : Ground H}
    {τ : ℕ → ℝ} {V : Filter Light.Index} {κ u r : ℝ}
variable {s p b : ℝ} {w : ℂ}
local notation "W" => placed (planeNet G.net) s
local notation "M₁" => planeNet G.net


structure Cuts (G : Ground H) (s κ : ℝ) (w : ℂ) (b p u : ℝ) where
  α : ℝ
  r : ℝ
  i : ℝ
  o : ℝ
  δ : ℝ
  η : ℝ
  scale : 0 < α
  size : α*b = p
  radius : r ∈ Ioo (0:ℝ) 1
  narrow : Stabilizer.Swap.Narrow b i o
  first : Pair (placed (planeNet G.net) s) κ w b δ i o
  second : Pair (placed (planeNet G.net) 1) κ 0 (α*b) η (α*i) (α*o)
  limit : α*o ≤ p+u/1024
  fits : α*o < p/r
  room : p/r < 1-u/8

theorem Cuts.target (v : Cuts G s κ w b p u) :
    Pair M₁ κ 0 p v.η (v.α*v.i) (v.α*v.o) := by
  have h := v.second
  rwa [placed_one,v.size] at h

theorem Cuts.positive (v : Cuts G s κ w b p u) : 0 < p/v.r :=
  div_pos v.target.target.positive v.radius.1

variable [TopologicalSpace.SeparableSpace H]

theorem pick (q : Lower.Source G τ V) (hd : Cell.Dilates G)
    (hs : 0 < s) (ht : Target W κ w b) (hp : Target M₁ κ 0 p)
    (hu : 0 < u) (hl : p ≤ 1-u/4)
    {Y : ℝ → Prop} (hy : ∀ᶠ r in 𝓝[<] (1:ℝ), Y r) :
    ∃ v : Cuts G s κ w b p u, Y v.r := by
  have hh : p < 1-u/8 := by linarith only [hu,hl]
  have hc : ContinuousAt (fun r : ℝ => p/r) 1 := by fun_prop (disch := norm_num)
  have hv : Tendsto (fun r : ℝ => p/r) (𝓝[<] 1) (𝓝 p) := by
    simpa using hc.continuousWithinAt (s := Iio (1:ℝ)) |>.tendsto
  have ha := div_pos hp.positive ht.positive
  have he : p/b*b = p := div_mul_cancel₀ _ ht.positive.ne'
  obtain ⟨r,hr,h₁,h₂,h₃⟩ := (hy.and ((hv.eventually_lt_const hh).and
    (((eventually_gt_nhds zero_lt_one).filter_mono
      (nhdsWithin_le_nhds (s := Iio (1:ℝ)))).and self_mem_nhdsWithin))).exists
  have hR : r ∈ Ioo (0:ℝ) 1 := ⟨h₂,h₃⟩
  have hh' : Target (placed M₁ 1) κ 0 (p/b*b) := by rw [placed_one,he]; exact hp
  obtain ⟨i,o,δ,η,hn,hf,hs',hl',hi,_,_⟩ :=
    Stabilizer.Similar.choose q hd hs one_pos ht hh' ha hu hR
  rw [he] at hl' hi
  exact ⟨⟨p/b,r,i,o,δ,η,ha,he,hR,hn,hf,hs',hl',hi,h₁⟩,hr⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Coefficient
end
