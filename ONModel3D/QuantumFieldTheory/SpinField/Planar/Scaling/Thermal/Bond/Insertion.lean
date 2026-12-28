module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Insertion.Sign
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Insertion.Moving

/-! One thermal insertion with its sign and its lattice normalization.
A magnetic pair away from the insertion can be left unbounded and the
lattice heat observable can be left unprojected in this pairing. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond

open Critical Critical.Interaction Filter MeasureTheory StatisticalMechanics
open NonGaussian (betaChi)
open NonGaussian.Pairing (integrableWords_of_limit)
open scoped InnerProductSpace Topology

variable {ν : State} {S : LatticeFamily} {Q : FieldLaw 2} {u : ℕ → ℕ}
    {hS : IsRawField S} {f : RealTest} {hup : ∀ i, 0 < u i}
    {L : Line Q} {a b e : ℝ} {n : ℕ} {H : Infrared.Dipole}

def Exterior (a : ℝ) (H : Infrared.Dipole) : Prop :=
  ∀ x, radius x < a → H.1 x = 0 ∧ H.2 x = 0

def insertion (ν : State) (hS : IsRawField S) (f : RealTest)
    (n : ℕ) (hn : 0 < n) (H : Infrared.Dipole) : ℝ :=
  (∫ σ, Unit.U ν 0 σ * Infrared.sample hS (probeUnit ν S f) (reciprocal n hn) H σ
    ∂ν.toMeasure) / Unit.p ν n

theorem insertion_eq (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (f : RealTest) (hn : 0 < n) (hH : Exterior a H) :
    insertion ν hS f n hn H = ⟪(Unit.p ν n)⁻¹ • P ν (a*n) 0,
      pair ν hS f H (reciprocal n hn)⟫_ℝ := by
  let G := Infrared.sample hS (probeUnit ν S f) (reciprocal n hn) H
  have hg (σ : SpinConfiguration 2) (η : Pattern 2 (ball (a*n))) :
      G (fillRegion _ σ η) = G σ := by
    apply Infrared.sample_congr
    intro x hx
    apply hH
    change radius (fun i => (reciprocal n hn).val * (x i : ℝ)) < a
    rw [radius_sample, div_lt_iff₀ (Nat.cast_pos.mpr hn)]
    apply mem_ball.mp
    by_contra hh
    exact hx (dite_eq_right hh)
  rw [insertion, exterior_pair hν _ _ _ hg, real_inner_smul_left, real_inner_comm,
    P, pair, ContinuousMap.inner_toLp, inv_mul_eq_div]
  simp only [starRingEnd_apply, star_trivial, wall_origin, G]

variable (hν : IsFreeBoundaryState betaChi ν) (hu : Tendsto u atTop atTop)
    (hc : HasFieldLimit atTop
      (fun i => law ν S (probeUnit ν S f) (reciprocal (u i) (hup i))) Q)
    (hd : L.Dimension e)
include hν hu hc hd

/-- Exact lattice thermal unit, with radii that may vary on the
realizing sequence. The same one dipole fixes every sign. -/
theorem Realizes.insertion (h : Realizes ν hS f hup L)
    (hw : L.Anchor (integrableWords_of_limit hc)) (ha : 0 < a)
    {v : ℕ → ℝ} (hv : Tendsto (fun i => v i / u i) atTop (𝓝 a)) :
    Strong hS f hup (fun i => (Unit.p ν (u i))⁻¹ • P ν (v i) 0)
      (a ^ (-e) • L.sphere (4*a)) :=
  (h.directed hν hc hw).insertion hν hu hc.1 hd ha hv

/-- The main mixed pairing of one true lattice heat bond and two
magnetic windows supported outside the sphere. -/
theorem Directed.pair_limit (h : Directed ν hS f hup L) (ha : 0 < a)
    (hH : Exterior a H) :
    Tendsto (fun i => Bond.insertion ν hS f (u i) (hup i) H) atTop
      (𝓝 (a ^ (-e) * ⟪L.sphere (4*a), dipole H (integrableWords_of_limit hc)⟫_ℝ)) := by
  have hv : Tendsto (fun i => a * (u i : ℝ) / u i) atTop (𝓝 a) :=
    tendsto_const_nhds.congr fun i => (mul_div_cancel_right₀ _ (Nat.cast_pos.mpr (hup i)).ne').symm
  have ht := (h.insertion hν hu hc.1 hd ha hv).inner hc.1 (strong_pair hS H hc)
  rw [real_inner_smul_left] at ht
  exact ht.congr fun i => (insertion_eq hν hS f (hup i) hH).symm

/-- Any two intermediate spheres give the same separated mixed kernel. -/
theorem Directed.pair_consistent (h : Directed ν hS f hup L) (ha : 0 < a)
    (hb : 0 < b) (h₁ : Exterior a H) (h₂ : Exterior b H) :
    a ^ (-e) * ⟪L.sphere (4*a), dipole H (integrableWords_of_limit hc)⟫_ℝ =
      b ^ (-e) * ⟪L.sphere (4*b), dipole H (integrableWords_of_limit hc)⟫_ℝ :=
  tendsto_nhds_unique (h.pair_limit hν hu hc hd ha h₁) (h.pair_limit hν hu hc hd hb h₂)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond
end
