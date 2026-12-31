module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Slice.Limit
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Read.Cut.Atomic
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Strong.Source.Result
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Scaled
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Corner.Invert.Result
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet.Disk.Arm
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Exterior
import Mathlib.Tactic.Linarith

/-! Read separated entropy defects on the actual source. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Slice

open Set Metric Filter MeasureTheory
open UniqueCFT.Modular.Inclusion (Ground)
open UniqueCFT.Entropy.PulseWord.Algebra
open Loop.Ratio (radius)
open Latitude (widths belt)

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {x : H} {θ κ s : ℝ} {I : Set ℝ} {X Y : ℝ → Set ℂ} {E : Set ℂ}

open Loop.Time
open Refined.Cell (envelope)
open Refined.Transverse (Circles)
open UniqueCFT.Entropy.Pulse (planeNet)

variable {τ : ℕ → ℝ} {V : Filter Light.Index}

open Critical Critical.Interaction NonGaussian
open Refined.Reading (Inside Ordinary)
open UniqueCFT.Entropy.Isolated (ExteriorFinite)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
    {P : FieldLaw 2} {ε : ℝ} {z : ℝ × ℝ} {t : ℝ × ℝ → ℝ}

section

variable [TopologicalSpace.SeparableSpace H]

theorem inside (q : Lower.Source G τ V) (hf : ExteriorFinite G.vacuum (planeNet G.net))
    (hx : ‖x‖ = 1) (h : Strong.Estimates x (planeNet G.net) 48 (1/200) ε)
    (hz : z ∈ Loop.patch) :
    Inside (Table.net G z) (envelope (radius z)) x G.vacuum (ball 0 2) := by
  have hk := ratio_mem hz
  obtain ⟨ha,hb⟩ := Reading.placed_info q hf hx h hz two_pos le_rfl
    (show 2+1/4 < Cell.chartRadius (radius z) by linarith only [Cell.chart_large hk])
  have w : Seamless (Table.net G z) :=
    (show Seamless (planeNet G.net) from ⟨q.planar,q.circles⟩).placed (orbit_pos hz)
  have hi : Apart (Table.net G z (ball 0 2)) (Table.net G z (envelope (radius z))).commutant := by
    rw [Apart,VonNeumannAlgebra.commutant_commutant]
    exact w.planar.isotone (ball_subset_ball (show 2 ≤ Cell.chartRadius (radius z) by
      linarith only [Cell.chart_large hk]))
  exact ⟨ha.swap hx hi,hb.swap q.unit hi⟩

theorem separated (q : Lower.Source G τ V) (hf : ExteriorFinite G.vacuum (planeNet G.net))
    (hm : Cell.Dilates G) (hx : ‖x‖ = 1) (h : Strong.Estimates x (planeNet G.net) 48 (1/200) ε)
    (ha : ∀ z ∈ Loop.patch, Surface.State G x (orbit z))
    (hd : ∀ z ∈ Loop.patch, Dyadic.Decay (Table.net G z) x G.vacuum)
    (ht : Dyadic.Choices G x t) : Separated G x t := by
  intro θ hθ I hi X Y he hg hw hr
  filter_upwards [he.exact q hm hθ hi (fun r h => circles (hr r h).1),
    hg.exact q hm hθ hi (fun r h => circles (hr r h).2.1),
    (he.inter hg).exact q hm hθ hi (fun r h => circles (hr r h).2.2.1),
    (he.union hg).exact q hm hθ hi (fun r h => circles (hr r h).2.2.2)] with r h₁ h₂ h₃ h₄ hI
  have hz : (θ,r) ∈ Loop.patch := ⟨hθ,hi hI⟩
  exact four_limit (ha _ hz) q.unit hx hz (Reading.ordinary q hf hx h hz) (hd _ hz)
    (zero_lt_one.trans (ht _ hz).1.1) (he.opened _ hI) (hg.opened _ hI)
    ((he.union hg).small _ hI) ⟨h₁ hI,h₂ hI,h₃ hI,h₄ hI⟩ (inside q hf hx h hz) (hw _ hI) (hr _ hI)

end

theorem physical (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (h : OnSource hν hS hp P (fun G ξ _ _ => Dyadic.Decays G ξ)) :
    OnSource hν hS hp P (fun G ξ _ _ => ∀ᶠ T in atTop,
      ∀ t, Dyadic.Choices G (ξ T) t → Separated G (ξ T) t) := by
  intro hP Δ hΔ hc τ ht hl hn U hu W hW ρ hρ x X r ha G K hD hY
  let q := Rigid.Special.Axis.MagneticNet.Disk.source hν hS ha hl hn hu hW ht
    (fun n => Real.exp_neg (τ n)) K
  let : TopologicalSpace.SeparableSpace
      (Light.Plane.Hilbert hν (Light.Plane.nested_le U hW) (ht.mono_left hu)) :=
    Recovery.Plane.Physical.separable hν hS ha hl hn hu hW ht fun n => Real.exp_neg (τ n)
  have hd := scaled hν hS p P τ ht hl hn U hu W hW K hD hY
  have hs := Corner.circles hν hS hp hP Δ hΔ hc τ ht hl hn U hu W hW ρ hρ x X r K hD hY
  have hi := Strong.narrow hν hS hp hP Δ hΔ hc τ ht hl hn U hu W hW ρ hρ x X r K hD hY
  obtain ⟨hv,hy⟩ := Read.Cut.atomic hν hS hp hP Δ hΔ hc τ ht hl hn U hu W hW ρ hρ x X r K hD hY
  have hb := h hP Δ hΔ hc τ ht hl hn U hu W hW ρ hρ x X r K hD hY
  have hf := q.pairs.exterior (Light.Plane.nested_le U hW) (ht.mono_left hu)
    q.unit q.planar q.outer
  have hk : Δ < 3 := by linarith only [(prepare_dimension hν hS hp hP hΔ).2]
  filter_upwards [hi.pole_estimates hk zero_lt_one,hy,hb] with T hm he hc' t hT
  exact separated q hf hd (Sphere.vector_norm ..) hm
    (fun _ hz => ⟨⟨q.planar,q.circles⟩,hs,orbit_pos hz,he,hv⟩) hc' hT

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Slice
