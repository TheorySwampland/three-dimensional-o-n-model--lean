module

public import ONModel3D.StatisticalMechanics.Stiffness.Continuity.Zone
public import ONModel3D.StatisticalMechanics.Stiffness.Continuity.Compare
public import ONModel3D.StatisticalMechanics.Stiffness.Continuity.Direction

/-! The comparisons along coordinate and face-diagonal normals in terms of
the momenta of the open period cube. The observable is supported on the
mirror plane through the origin. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Continuity

open MeasureTheory ProbabilityTheory
open QFTInfra.LatticeMaximalCorrelation (Configuration IsLocalL2 IsReflectionPositiveState)
open scoped ComplexConjugate Topology

theorem wave_single (i : Fin 3) (k : Momentum) :
    wave (Pi.single i 1) (point k) = Complex.exp (((k i : ℝ) : ℂ) * Complex.I) := by
  rw [wave_point,mul_comm]
  congr 3
  rw [Finset.sum_eq_single i (fun j _ hj => by simp [Pi.single_eq_of_ne hj]) (by simp)]
  simp

theorem wave_plus (i j : Fin 3) (k : Momentum) : wave (Pi.single i 1 + Pi.single j 1) (point k) =
    Complex.exp (((k i + k j : ℝ) : ℂ) * Complex.I) := by
  rw [wave_add,wave_single,wave_single,← Complex.exp_add]
  push_cast
  ring_nf

theorem wave_minus (i j : Fin 3) (k : Momentum) :
    wave (Pi.single i 1 + Pi.single j (-1)) (point k) =
      Complex.exp (((k i - k j : ℝ) : ℂ) * Complex.I) := by
  rw [Pi.single_neg,wave_add,wave_neg,wave_single,wave_single,← Complex.exp_conj,
    ← Complex.exp_add,map_mul,Complex.conj_ofReal,Complex.conj_I]
  push_cast
  ring_nf

/-- The two momenta differ by half a period in the coordinates other than `l`. -/
def Opposite (l : Fin 3) (k q : Momentum) : Prop :=
  q l = k l ∧ ∀ m, m ≠ l → q m = k m + Real.pi ∨ q m = k m - Real.pi

theorem Opposite.point_eq {l : Fin 3} {k q : Momentum} (h : Opposite l k q) :
    point q = point k + Frame.halfShift l := by
  have hp : 2 * Real.pi ≠ 0 := by positivity
  funext m
  change ((q m / (2 * Real.pi) : ℝ) : UnitAddCircle) =
    ((k m / (2 * Real.pi) : ℝ) : UnitAddCircle) + if m = l then 0 else Frame.half
  split_ifs with hm
  · rw [hm,h.1,add_zero]
  · rw [Frame.half,← AddCircle.coe_add]
    rcases h.2 m hm with h | h
    · congr 1
      rw [h]
      field_simp
    · rw [← AddCircle.coe_add_period 1 (q m / (2 * Real.pi))]
      congr 1
      rw [h]
      field_simp
      ring

theorem cos_le_of_abs_le {a b : ℝ} (h : |a| ≤ |b|) (hb : |b| ≤ Real.pi) :
    Real.cos b ≤ Real.cos a := by
  rw [← Real.cos_abs a,← Real.cos_abs b]
  exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) hb h

variable {S : Type} [MeasurableSpace S] {μ : Measure (Configuration S)} [IsFiniteMeasure μ]
  {O : Configuration S → ℝ} {A : Set Site} {F : Momentum → ℂ} {k k' q q' : Momentum}
  {i j l : Fin 3} (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l)
  (hμ : IsReflectionPositiveState μ) (hA : A.Finite) (hO : IsLocalL2 μ A O)
  (hF : HasSymbol (autocov μ O) 0 F)

omit [IsFiniteMeasure μ] in
include hμ hO hF in
theorem autocov_density : Density (autocov μ O) (fun t => (F (toZone t)).re) :=
  density_of_symbol hF (autocov_neg hμ hO.memLp)

include hij hil hjl hμ hA hO hF

/-- Along a coordinate the density decreases in the modulus of the angle, and
its product with one minus the cosine increases. -/
theorem axis_compare (h0 : ∀ y ∈ A, y i = 0) (hk : k ∈ interior zone) (hk0 : k ≠ 0)
    (hk' : k' ∈ interior zone) (hk0' : k' ≠ 0) (hj : k' j = k j) (hl : k' l = k l)
    (hi : |k i| ≤ |k' i|) :
    0 ≤ (F k).re ∧ (F k').re ≤ (F k).re ∧
      (1 - Real.cos (k i)) * (F k).re ≤ (1 - Real.cos (k' i)) * (F k').re := by
  let E := Frame.axis i j l hij hil hjl
  have hs := Frame.axis_single i j l hij hil hjl
  have hc := coupled_layer E hμ hA (fun y hy => by
    change 2 * y i = 0
    rw [h0 y hy,mul_zero]) hO
  have hd := autocov_density hμ hO hF
  have hv (p : Momentum) : (wave E.normal.v (point p)).re = Real.cos (p i) := by
    change (wave (Pi.single i 1) (point p)).re = _
    rw [wave_single,Complex.exp_ofReal_mul_I_re]
  have hz : |k' i| ≤ Real.pi := by
    rw [interior_zone] at hk'
    exact (abs_lt.mpr (hk' i)).le
  have h := density_compare hμ hc hd hs (density_continuousAt hF hk hk0)
    (density_continuousAt hF hk' hk0')
    (by change wave (Pi.single j 1) _ = wave (Pi.single j 1) _; rw [wave_single,wave_single,hj])
    (by change wave (Pi.single l 1) _ = wave (Pi.single l 1) _; rw [wave_single,wave_single,hl])
    (by rw [hv,hv]; exact cos_le_of_abs_le hi hz)
  have hn := density_nonneg hμ hc hd hs (density_continuousAt hF hk hk0)
  rw [hv,hv,density_point hk,density_point hk'] at h
  rw [density_point hk] at hn
  exact ⟨hn,h⟩

/-- Along a face diagonal the sum over the half period decreases. -/
theorem diagonal_compare (h0 : ∀ y ∈ A, y i = 0 ∧ y j = 0) (hk : k ∈ interior zone) (hk0 : k ≠ 0)
    (hk' : k' ∈ interior zone) (hk0' : k' ≠ 0) (hq : q ∈ interior zone) (hq0 : q ≠ 0)
    (hq' : q' ∈ interior zone) (hq0' : q' ≠ 0) (hkq : Opposite l k q) (hkq' : Opposite l k' q')
    (hs : k' i + k' j = k i + k j) (hl : k' l = k l)
    (hd : Real.cos (k' i - k' j) ≤ Real.cos (k i - k j)) :
    (F k').re + (F q').re ≤ (F k).re + (F q).re := by
  let E := Frame.diagonal i j l hij hil hjl
  let H := Frame.diagonalHalf i j l hij hil hjl
  have hc := coupled_layer E hμ hA (fun y hy => by
    change y i + (-1) * y j = 0
    rw [(h0 y hy).1,(h0 y hy).2,mul_zero,add_zero]) hO
  have hv (p : Momentum) : (wave E.normal.v (point p)).re = Real.cos (p i - p j) := by
    change (wave (Pi.single i 1 + Pi.single j (-1)) (point p)).re = _
    rw [wave_minus,Complex.exp_ofReal_mul_I_re]
  have hp : point k + H.shift = point q := hkq.point_eq.symm
  have hp' : point k' + H.shift = point q' := hkq'.point_eq.symm
  have h := density_compare_double hμ hc (autocov_density hμ hO hF) H
    (density_continuousAt hF hk hk0) (by rw [hp]; exact density_continuousAt hF hq hq0)
    (density_continuousAt hF hk' hk0') (by rw [hp']; exact density_continuousAt hF hq' hq0')
    (by
      change wave (Pi.single i 1 + Pi.single j 1) _ = wave (Pi.single i 1 + Pi.single j 1) _
      rw [wave_plus,wave_plus,hs])
    (by change wave (Pi.single l 1) _ = wave (Pi.single l 1) _; rw [wave_single,wave_single,hl])
    (by rw [hv,hv]; exact hd)
  rwa [hp,hp',density_point hk,density_point hk',density_point hq,density_point hq'] at h

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Continuity
end
