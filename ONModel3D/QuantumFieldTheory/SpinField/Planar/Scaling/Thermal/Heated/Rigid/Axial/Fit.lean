module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Axial.Mark
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Axial.Space

/-! The comparison reading is allowed an arbitrary primary component.
Its bare and marked spin cannot both agree with an axial descendant
unless that descendant has zero coefficient. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Axial

open Critical Filter MeasureTheory Stress
open Critical.Interaction hiding radius
open QFTInfra.Foundation QFTInfra.CFT
open Stress.Geometry
open Stress.Insertion.Radial hiding step pole shrink
open Stress.Fusion.Odd hiding site shrink
open Dose.Leg
open Dose.Leg.Insert (site site_ne site_inside site_radius buffer prepare)
open Dose.Neutral.Dipole (base Profile)
open Dose.Neutral.Angular (step)
open NonGaussian.Pairing (WordBound)
open scoped Topology InnerProductSpace

variable {K : Kernel 2} {Q : FieldLaw 2} {μ : Crossing.Spectrum} {Δ d e c t : ℝ}
    {i j k : Fin 3} {x y z : Magnetic K Δ}

open Stress.Fixed (Observable)
open Horizon (Scale)
open Substitute (pulse atom pegs pitch gain)
open Buffer (shrink shrink_pos)
open Truncate (Strong high)
open StatisticalMechanics StatisticalMechanics.PhaseDiagram

variable {ν : Collision.State} {S : LatticeFamily} {p : RealTest} {hS : IsRawField S}
    {m : Scale ν S hS p Q} {r : Bond.Radial Q Δ μ} {W : Ultrafilter ℕ}
    {s : ℝ} {u : ℕ → Site} {w : ℕ → ℕ} {l : ℕ → Observable → ℝ}


variable {x y : Magnetic r.K Δ} {f : ℕ → Observable → ℝ}

def Blank (K : Kernel 2) (Δ : ℝ) (x : Magnetic K Δ) : Prop :=
  ∀ z ∈ realSpan K Δ, ⟪x,z⟫_ℝ = 0

theorem Line.blank (L : Line r.K Δ i) (hb : x ∈ Band (magneticExtension r.K) Δ Δ)
    (hz : ⟪x,pole r.K Δ (site i)⟫_ℝ = 0) : Blank r.K Δ x := by
  have ha := (L.anchor (pair_ne i).1 (plain L.geometry i)).1
  rw [in_sector (L.center (pole_real (site_ne i) (site_inside i))) hb] at hz
  have hp := right_ne_zero_of_mul (ha.trans_ne one_ne_zero)
  intro z h
  rw [in_sector (L.center h) hb,(mul_eq_zero.mp hz).resolve_left hp,mul_zero]

private theorem vanish {a b c d t u : ℝ} (hn : a*d ≠ c*b)
    (h : b*t-a*u = 0) (h' : d*t-c*u = 0) : t = 0 := by
  apply (mul_eq_zero.mp (show (a*d-c*b)*t = 0 by
    linear_combination a*h' - c*h)).resolve_left (sub_ne_zero.mpr hn)

theorem Data.blank (D : Data r e i)
    (hb : x ∈ Band (magneticExtension r.K) Δ (Δ+1)) (hs : Signed r.K Δ i x)
    (hy : y ∈ Band (magneticExtension r.K) Δ Δ)
    (hp : ⟪x-y,pole r.K Δ (site i)⟫_ℝ = 0)
    (ht : ⟪x-y,prepare r.K Δ e i D.ground⟫_ℝ = 0) : Blank r.K Δ x := by
  have hP := pole_real (K := r.K) (Δ := Δ) (site_ne i) (site_inside i)
  have hT := Insert.real r D.line.geometry D.wick i e D.neutral
  rw [inner_sub_left,D.line.coordinate hs hb hP,in_sector (D.line.center hP) hy] at hp
  rw [inner_sub_left,D.line.coordinate hs hb hT,in_sector (D.line.center hT) hy] at ht
  intro z hz
  rw [D.line.coordinate hs hb hz,vanish D.independent hp ht,mul_zero]

structure Cost (m : Scale ν S hS p Q) (l : ℕ → Observable → ℝ) (γ : ℝ) : Prop where
  reading : ∀ᶠ n in atTop, Reader (m.β n) (2*m.u n) (l n)
  power : Ground.Power m.u m.β l γ

theorem Cost.bound {γ : ℝ} (h : Cost m l γ) :
    ∃ N > (0:ℝ), ∀ᶠ n in atTop, Reader (m.β n) (2*m.u n) (l n) ∧
      Strong (m.β n) 128 (l n) (2*m.u n) N := by
  obtain ⟨A,hA,ha⟩ := h.power
  exact ⟨A*((2:ℕ):ℝ)^γ,by positivity,h.reading.and (ha _ le_rfl)⟩

theorem Data.fit (D : Data r e i) (he : Dose.Budget.Eliminates ν)
    (hΔ : Δ ≤ 1) (hW : (W : Filter ℕ) ≤ atTop)
    (hx : m.Represents r l W x) (hb : x ∈ Band (magneticExtension r.K) Δ (Δ+1))
    (hs : Signed r.K Δ i x) (hl : Cost m l (Δ+1)) (hf : Cost m f Δ)
    (hu : Tendsto (fun n => m.atSite n (u n)) atTop (𝓝 (site i)))
    (hz : ∀ᶠ n in atTop, l n (poleTest m r u n) = f n (poleTest m r u n))
    (hm : Tendsto (marked m r u (l-f)) W (𝓝 0)) : Blank r.K Δ x := by
  obtain ⟨y,hy,hr⟩ := hf.power.reading r hf.reading D.line.pos.le (by linarith only [hΔ]) hW
  have hrep : m.Represents r (l-f) W (x-y) := by
    intro a z ha
    rw [inner_sub_left]
    exact (hx a z ha).sub (hr a z ha)
  have hz' : ∀ᶠ n in (W : Filter ℕ), (l-f) n (poleTest m r u n) = 0 :=
    (hz.filter_mono hW).mono fun _ hn => sub_eq_zero.mpr hn
  have hp := tendsto_nhds_unique (pole_read hrep hu)
    (tendsto_const_nhds.congr' (hz'.mono fun _ hh => hh.symm))
  refine D.blank hb hs hy hp (D.mark_zero he hW hrep ?_ hu hz' hm)
  obtain ⟨M,hM,h₁⟩ := hl.bound
  obtain ⟨N,hN,h₂⟩ := hf.bound
  refine ⟨M+N,by positivity,?_⟩
  filter_upwards [h₁.filter_mono hW,h₂.filter_mono hW] with n hn hn'
  exact ⟨hn.1.subtract hn'.1,hn.2.subtract hn'.2⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Axial
end
