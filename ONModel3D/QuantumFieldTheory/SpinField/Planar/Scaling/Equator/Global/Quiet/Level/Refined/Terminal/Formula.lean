module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Terminal.Decompose
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Refinement.Actual
import Mathlib.Tactic.Ring

/-! Separate the mesh-dependent local value from the two actual far charges and the chart correction. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Terminal

open Set Metric
open Refined.Cell (tile index Resolves algebra envelope sheets index_mono index_inter index_sdiff)
open Refined.Refinement (live mem_live live_algebra Ignores)
open Refined.Reading (Mesh value)
open UniqueCFT.Entropy.PulseWord.Algebra (chargeAt mutualInfo)
open Corner.Mix (reading)
open scoped ENNReal

variable {ι : Type*} [DecidableEq ι] [Fintype ι] {D : ι → Set ℂ}
    {F E W V : Set ℂ} {κ a s : ℝ} {f : Finset (Finset ι) → ℝ}
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : Set ℂ → VonNeumannAlgebra H} {x Ω : H}

local notation "𝓒" => envelope κ
local notation "𝓘" => index 𝓒 D
local notation "𝓐" => algebra M 𝓒 D

def change (M : Set ℂ → VonNeumannAlgebra H) (x Ω : H) (A B C : Set ℂ) :=
  (chargeAt x (M A) (M B) (M C)).toReal - (chargeAt Ω (M A) (M B) (M C)).toReal

def distant (M : Set ℂ → VonNeumannAlgebra H) (x : H) (V E : Set ℂ) :=
  mutualInfo x (M V).commutant (M E)

def offset (M : Set ℂ → VonNeumannAlgebra H) (x Ω : H) (V W F E : Set ℂ) :=
  -change M x Ω (W ∩ F) (W ∩ E) (F \ closure W) +
    change M x Ω (W \ closure E) (W \ closure F) ((V \ closure W) \ closure E) +
    ((distant M x V E - distant M x V F) - (distant M Ω V E - distant M Ω V F)) +
    2 * (Corner.Mix.reading (M E) x Ω - Corner.Mix.reading (M F) x Ω) -
    (Corner.Mix.reading (M (W ∩ E)) x Ω - Corner.Mix.reading (M (W ∩ F)) x Ω) +
    (Corner.Mix.reading (M (W \ closure F)) x Ω - Corner.Mix.reading (M (W \ closure E)) x Ω)

theorem live_index (V : Set ℂ) (D : ι → Set ℂ) : live V D = index V D V := by
  ext i
  rw [mem_live,Cell.mem_index]
  exact ⟨fun ⟨z,hz⟩ => ⟨z,hz,hz.1⟩,fun ⟨z,hz,_⟩ => ⟨z,hz⟩⟩

def energy (κ a : ℝ) (D : ι → Set ℂ) (f : Finset (Finset ι) → ℝ) (S : Set ℂ) :=
  (sheets κ a D).energy f (index (envelope κ) D S)

def localPart (κ a : ℝ) (D : ι → Set ℂ) (f : Finset (Finset ι) → ℝ) (W F E : Set ℂ) :=
  (energy κ a D f (W ∩ E) - energy κ a D f (W ∩ F)) -
  (energy κ a D f (W \ closure F) - energy κ a D f (W \ closure E))

def Away (W F E : Set ℂ) (a : ℝ) : Prop :=
  ∀ z ∉ closure W, ∀ w ∈ E \ closure F, 16*a < dist z w

theorem formula (m : Mesh M x Ω κ a D f) (hf : Ignores (live 𝓒 D) f)
    (d : Resolves 𝓒 D F) (e : Resolves 𝓒 D E) (w : Resolves 𝓒 D W)
    (he : F ⊆ E) (hw : E \ F ⊆ W) (hg : Away W F E a) :
    2 * (Reading.value M x Ω κ a D f E - Reading.value M x Ω κ a D f F) =
      localPart κ a D f W F E + offset M x Ω 𝓒 W F E := by
  have v : Resolves 𝓒 D 𝓒 := ⟨m.chart.open_base,Subset.rfl,fun _ => .inl fun _ h => h.1⟩
  have hc : 𝓘 E \ 𝓘 F ⊆ 𝓘 W := by
    rw [← index_sdiff d]
    exact index_mono fun _ h => hw ⟨h.1,fun k => h.2 (subset_closure k)⟩
  have h₁ := Cell.far m.ratio m.step m.fine (d.sdiff w) (e.sdiff d)
    (fun z hz => hg z hz.2)
  have h₂ := Cell.far m.ratio m.step m.fine ((v.sdiff w).sdiff e) (e.sdiff d)
    (fun z hz => hg z hz.1.2)
  rw [index_sdiff w,index_sdiff d] at h₁
  rw [index_sdiff e,index_sdiff w,index_sdiff d] at h₂
  have hl := live_algebra M 𝓒 D
  rw [live_index] at hf hl
  have h := decompose m.tested hl hf (index_mono he) (index_mono e.inside)
    (index_mono w.inside) hc h₁ h₂
  rw [← index_inter e,← index_inter d,← index_sdiff e W,← index_sdiff d W,
    ← index_sdiff w F,← index_sdiff w 𝓒,← index_sdiff e] at h
  simp only [gain,Parity.cost,Parity.outerInfo,Parity.outside,m.chart.full,
    d.algebra_eq m.chart,e.algebra_eq m.chart,(w.inter e).algebra_eq m.chart,
    (w.inter d).algebra_eq m.chart,(w.sdiff d).algebra_eq m.chart,(w.sdiff e).algebra_eq m.chart,
    (d.sdiff w).algebra_eq m.chart,((v.sdiff w).sdiff e).algebra_eq m.chart] at h
  unfold Reading.value Reading.onRegion localPart energy offset change distant
  rw [h]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Terminal
end
