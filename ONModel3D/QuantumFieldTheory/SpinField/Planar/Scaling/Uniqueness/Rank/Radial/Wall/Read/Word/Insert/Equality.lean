module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read.Word.Insert.Threshold

/-! Identifying a positive terminal energy only requires a cross test
strictly above the dipole floor. No gap size is imposed on the lattice
history beyond its exponent being below three. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read.Word

open Critical Filter MeasureTheory Stress
open Critical.Interaction hiding radius
open QFTInfra.Foundation QFTInfra.CFT
open Stress.Geometry
open Stress.Insertion.Radial hiding step
open Thermal.Infrared
open Thermal.Dose.Leg (Magnetic Geometry)
open Thermal.Dose.Neutral.Dipole (vacuum base)
open Thermal.Dose.Neutral.Fourier (Label)
open NonGaussian.Pairing (WordBound)
open Thermal.Crossing (Spectrum)
open Stress.Fusion.Odd (Full)
open Channel (ground)
open Wedge
open scoped Topology InnerProductSpace

variable {Q : FieldLaw 2} {μ : Spectrum} {K : Kernel 2} {Δ d e J p : ℝ}
  {x y : Magnetic K Δ} {t : ℕ → ℝ} {u : ℕ → Magnetic K Δ} {h : Geometry K Δ}

open Thermal.Dose.Neutral
open Thermal.Dose.Neutral.Dipole (plain shift lower_trace)
open Thermal.Dose.Neutral.Fourier (cosine charge)
open Thermal.Dose.Neutral.Dipole (pairAt traceAt shot)
variable {v w : Point 2} {z : Config 2 2}

variable (r : Thermal.Bond.Radial Q Δ μ) (g : Geometry r.K Δ)
    (ho : OrthogonalLaw (Q.map (fun ω => r.unit.val • ω)))
    (hs : Spin.Sector (Thermal.Infrared.Pair.centered r.K Δ))
    (hf : Channel.Floor r.K Δ e) (he : 1 ≤ e) (hd : d < 3)
    {v : Magnetic r.K Δ} (hv : Eigen (magneticExtension r.K) Δ d v)
    (hn : v ∈ Thermal.Dose.Leg.Insert.neutral r.K Δ)
    (hz : ⟪v,vacuum r.K Δ⟫_ℝ = 0) (ht : Detected v) (hp : PairPositive v) (h₀ : v ≠ 0)
include g ho hs hf he hd hv hn hz ht hp h₀

theorem detectable :
    e ≤ d ∧ ⟪v,base r.K Δ⟫_ℝ ≠ 0 ∧ DipoleLaw r.K Δ d v := by
  have hl : e ≤ d := le_of_not_gt fun hlt => h₀ (ht fun a =>
    hidden_pair g hf hlt hv hz a.good a.neutral)
  have hh {z : Config 2 2} (hgood : Good z) :=
    pair_formula (h := g) (Dipole.vacuum_unit r g) hs hf he hl hd hv hp hz hgood
  refine ⟨hl,?_,?_⟩
  · intro hbase
    apply h₀
    refine ht fun a => ?_
    have ha := hh a.good
    rw [hbase,mul_zero] at ha
    rw [Fourier.Label.read,Fourier.two a.neutral,Fin.sum_univ_two]
    exact ha
  intro v' w' hgood
  have ha := hh hgood
  rw [plain,inner_add_right,← Wedge.Kernel.two_color r ho g hn hgood] at ha
  simp only [Matrix.cons_val_zero,Matrix.cons_val_one] at ha
  linarith only [ha]

theorem equal (hw : WordBound Q) (hu : Full r.K Δ)
    (hb : FiniteDimensional ℝ (Band (magneticExtension r.K) Δ (Δ+1)))
    (hg : ⟪ground g e,base r.K Δ⟫_ℝ ≠ 0)
    (hi : e < d → DipoleLaw r.K Δ d v → Inserts d e v (ground g e)) :
    d = e ∧ ⟪v,base r.K Δ⟫_ℝ ≠ 0 := by
  obtain ⟨hl,ha,hv'⟩ := detectable r g ho hs hf he hd hv hn hz ht hp h₀
  refine ⟨?_,ha⟩
  rcases hl.eq_or_lt with h|h
  · exact h.symm
  have hy := Channel.ground_eigen g (one_pos.trans_le he) hf
  have hm := Wedge.Ground.neutral g e
  exact same r g hw (Wedge.Kernel.real_sector r ho g hu) hb
    (one_pos.trans_le (he.trans hl)) (one_pos.trans_le he) hn hm hv hy hv'
    (pair_law r g ho hs hf he (lt_add_one _) (hl.trans_lt hd) hy hm) ha hg (hi h hv')

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read.Word
end
