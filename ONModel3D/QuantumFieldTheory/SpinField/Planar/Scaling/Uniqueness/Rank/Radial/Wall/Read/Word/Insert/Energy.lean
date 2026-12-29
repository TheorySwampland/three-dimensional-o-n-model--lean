module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Wedge.Endpoint

/-! An eigenvector detected by a neutral dipole and the mixed endpoint
insertion suffice to identify the highest energy. The dipole detection
is made after the common smoothing limit. -/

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

def Detected {K : Kernel 2} {Δ : ℝ} (x : Magnetic K Δ) : Prop :=
  (∀ a : Label 0, ⟪x,a.read K Δ⟫_ℝ = 0) → x = 0

theorem Detected.bounds (hv : Detected x) (hg : Geometry K Δ)
    (h₀ : Thermal.Infrared.Pair.UnitVacuum K Δ)
    (hW : Spin.Sector (Thermal.Infrared.Pair.centered K Δ))
    (hf : Channel.Floor K Δ e) (he : 1 ≤ e) (hd : d < e+1) (hd' : d < 3)
    (hx : Eigen (magneticExtension K) Δ d x) (hc : ⟪x,vacuum K Δ⟫_ℝ = 0)
    (hn : x ≠ 0) :
    e ≤ d ∧ ⟪x,base K Δ⟫_ℝ ≠ 0 := by
  have hl : e ≤ d := le_of_not_gt fun hlt => hn (hv fun a =>
    hidden_pair hg hf hlt hx hc a.good a.neutral)
  refine ⟨hl,fun hz => hn (hv fun a => ?_)⟩
  exact (Wedge.Pair.response hg h₀ hW hf (he.trans hl) hd hd' hx hc a.good a.neutral).trans
    (by rw [hz,mul_zero])

theorem identify (r : Thermal.Bond.Radial Q Δ μ) (h : Geometry r.K Δ)
    (ho : OrthogonalLaw (Q.map (fun ω => r.unit.val • ω)))
    (hs : Spin.Sector (Thermal.Infrared.Pair.centered r.K Δ))
    (hf : Channel.Floor r.K Δ e) (hw : WordBound Q) (hu : Full r.K Δ)
    (hb : FiniteDimensional ℝ (Band (magneticExtension r.K) Δ (Δ+1)))
    (he : 1 ≤ e) (hd : d < e+1) (hd' : d < 3)
    {x : Magnetic r.K Δ} (hx : Eigen (magneticExtension r.K) Δ d x)
    (hn : x ∈ Thermal.Dose.Leg.Insert.neutral r.K Δ) (hc : ⟪x,vacuum r.K Δ⟫_ℝ = 0)
    (hv : Detected x) (hne : x ≠ 0)
    (hi : Inserts d e x (ground h e)) (hz : ⟪ground h e,base r.K Δ⟫_ℝ ≠ 0) :
    d = e ∧ ⟪x,base r.K Δ⟫_ℝ ≠ 0 := by
  obtain ⟨hl,hx'⟩ := hv.bounds h (Thermal.Dose.Neutral.Dipole.vacuum_unit r h) hs
    hf he hd hd' hx hc hne
  have hy := Channel.ground_eigen h (one_pos.trans_le he) hf
  have hm := Wedge.Ground.neutral h e
  exact ⟨same r h hw (Wedge.Kernel.real_sector r ho h hu) hb (one_pos.trans_le (he.trans hl))
    (one_pos.trans_le he) hn hm hx hy
    (pair_law r h ho hs hf (he.trans hl) hd hd' hx hn)
    (pair_law r h ho hs hf he (lt_add_one _) (hl.trans_lt hd') hy hm) hx' hz hi,hx'⟩

structure Highest (h : Geometry K Δ) (e : ℝ) (x : Magnetic K Δ)
    (t : ℕ → ℝ) (u : ℕ → Magnetic K Δ) : Prop where
  test : ∀ d y, Summit (magneticExtension K) Δ x t u d y →
    y ∈ Thermal.Dose.Leg.Insert.neutral K Δ ∧ ⟪y,vacuum K Δ⟫_ℝ = 0 ∧
      Detected y ∧ Inserts d e y (ground h e)

theorem resolve (hi : Inverse (magneticExtension K) Δ J p x t u)
    (ht : Highest (t := t) (u := u) h e x)
    (hr : ∃ μ, ∃ r : Thermal.Bond.Radial Q Δ μ, r.K = K ∧
      WordBound Q ∧ OrthogonalLaw (Q.map (fun ω => r.unit.val • ω)))
    (hu : Full K Δ) (hw : Spin.Sector (Thermal.Infrared.Pair.centered K Δ))
    (hf : Channel.Floor K Δ e)
    (hb : FiniteDimensional ℝ (Band (magneticExtension K) Δ (Δ+1)))
    (he : 1 ≤ e) (hp : p < e+1) (hp' : p < 3)
    (hz : ⟪ground h e,base K Δ⟫_ℝ ≠ 0) :
    x ∈ Band (magneticExtension K) Δ e ∧ (⟪x,ground h e⟫_ℝ = 0 → x = 0) := by
  by_cases hx : x = 0
  · exact ⟨hx.symm ▸ Submodule.zero_mem _,fun _ => hx⟩
  obtain ⟨μ,r,rfl,hw',ho⟩ := hr
  obtain ⟨d,hd,y,hy⟩ := hi.summit h.conformal h.bounded hx
  obtain ⟨hn,hc,hv,hm⟩ := ht.test d y hy
  obtain ⟨rfl,hr'⟩ := identify r h ho hw hf hw' hu hb he (hd.trans_lt hp) (hd.trans_lt hp')
    hy.eigen hn hc hv hy.nonzero hm hz
  refine ⟨hy.band,fun hh => ?_⟩
  have hg := Channel.ground_eigen h (one_pos.trans_le he) hf
  rw [hi.pair h.conformal h.bounded hy hg] at hh
  rw [ground_read (h := h) hy.eigen.band hf (one_pos.trans_le he),hh,mul_zero] at hr'
  exact (hr' rfl).elim

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read.Word
end
