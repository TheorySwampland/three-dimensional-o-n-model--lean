module

public import ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Coupling.Cube
public import ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Coupling.Reading
import ONModel3D.StatisticalMechanics.LayerBridge.Capacity.Slope

/-! The conditional ratios of the two planes and their integrals in terms of the shares
of the first plane, critical-state/work/moderate.md, section seven, item 2. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Coupling

open MeasureTheory LeeYang PhaseDiagram Finset
open LayerBridge.Capacity (exchange)
open Large.Plane (localRatio)
open Exchange (tableRatio)
open scoped unitInterval

variable {N : ℕ+} {a b c d : Fin N} {V E : Type} [Fintype V] [Fintype E]
  {u v : E → V} {J : E → ℝ}

/-- The ratio of the first plane for a table of shares. -/
def tilted (a b c d : Fin N) (u v : E → V) (J t : E → ℝ) (η : V → Spin N) (s : V → I) : ℝ :=
  tableRatio u v J t (first a b c d η s)

theorem tilted_pos (hJ : ∀ e, 0 ≤ J e) (t : E → ℝ) (η : V → Spin N) (s : V → I) :
    0 < tilted a b c d u v J t η s := zero_lt_one.trans_le (Exchange.one_le_tableRatio hJ t _)

variable (u v J) in
theorem continuous_tilted (h : Distinct a b c d) (t : E → ℝ) :
    Continuous fun p : (V → Spin N) × (V → I) => tilted a b c d u v J t p.1 p.2 :=
  continuous_ratio (u := u) (v := v) (J := J) t h

variable (u v J) in
theorem continuous_tilted_complement (h : Distinct a b c d) (t : E → ℝ) :
    Continuous fun p : (V → Spin N) × (V → I) => tilted a b c d u v J t p.1 (complement p.2) := by
  have hc : Continuous fun p : (V → Spin N) × (V → I) =>
      ((p.1, complement p.2) : (V → Spin N) × (V → I)) :=
    continuous_fst.prodMk (continuous_complement.comp continuous_snd)
  have h1 := (continuous_tilted u v J h t).comp hc
  exact h1

omit [Fintype V] in
theorem continuous_read (h : Distinct a b c d) {Φ : (V → ℝ) → ℝ}
    (hΦ : ContinuousOn Φ (Set.Icc 0 1)) :
    Continuous fun p : (V → Spin N) × (V → I) => Φ (first a b c d p.1 p.2) :=
  hΦ.comp_continuous continuous_first fun _ => first_mem h _ _

omit [Fintype V] in
theorem continuous_field_read (h : Distinct a b c d) {Φ : (V → ℝ) → ℝ}
    (hΦ : ContinuousOn Φ (Set.Icc 0 1)) :
    Continuous fun η : V → Spin N => Φ fun k => planar a b (η k) :=
  hΦ.comp_continuous (continuous_planar_field a b) (planar_field_mem h)

variable (u v J) in
theorem integral_first (h : Distinct a b c d) (t : E → ℝ) {Ψ : (V → ℝ) → ℝ}
    (hΨ : ContinuousOn Ψ (Set.Icc 0 1)) :
    ∫ η, localRatio a b u v J 0 t η * Ψ (fun k => planar a b (η k)) *
        Real.exp (exchange u v J η) ∂prior V N =
      ∫ η, shareMean a b c d u v J
        (fun η s => tilted a b c d u v J t η s * Ψ (first a b c d η s)) η ∂prior V N := by
  refine integral_reading (R := fun η => localRatio a b u v J 0 t η *
    Ψ fun k => planar a b (η k)) h
    ((Large.Plane.continuous_localRatio t).mul (continuous_field_read h hΨ)) fun η s z => ?_
  rw [localRatio_first t h, planar_field_mix]
  rfl

variable (u v J) in
theorem integral_second (h : Distinct a b c d) (t : E → ℝ) {Φ : (V → ℝ) → ℝ}
    (hΦ : ContinuousOn Φ (Set.Icc 0 1)) :
    ∫ η, localRatio c d u v J 0 t η * Φ (fun k => planar a b (η k)) *
        Real.exp (exchange u v J η) ∂prior V N =
      ∫ η, shareMean a b c d u v J
        (fun η s => tilted a b c d u v J t η (complement s) * Φ (first a b c d η s)) η
          ∂prior V N := by
  refine integral_reading (R := fun η => localRatio c d u v J 0 t η *
    Φ fun k => planar a b (η k)) h
    ((Large.Plane.continuous_localRatio t).mul (continuous_field_read h hΦ)) fun η s z => ?_
  rw [localRatio_second t h, planar_field_mix]
  rfl

theorem integral_log (h : Distinct a b c d) (hJ : ∀ e, 0 ≤ J e) (t : E → ℝ) :
    ∫ η, localRatio a b u v J 0 t η * Real.log (localRatio a b u v J 0 t η) *
        Real.exp (exchange u v J η) ∂prior V N =
      ∫ η, shareMean a b c d u v J
        (fun η s => tilted a b c d u v J t η s * Real.log (tilted a b c d u v J t η s)) η
          ∂prior V N := by
  have hc := Large.Plane.continuous_localRatio (N := N) (a := a) (b := b) (u := u) (v := v)
    (J := J) (h := 0) t
  refine integral_reading (R := fun η => localRatio a b u v J 0 t η *
    Real.log (localRatio a b u v J 0 t η)) h (hc.mul (hc.log fun η => (zero_lt_one.trans_le
    (Large.Plane.one_le_localRatio hJ (fun _ => le_rfl) t η)).ne')) fun η s z => ?_
  rw [localRatio_first t h]
  rfl

variable (u v J) in
theorem integral_ratio (h : Distinct a b c d) (t : E → ℝ) :
    ∫ η, localRatio a b u v J 0 t η * Real.exp (exchange u v J η) ∂prior V N =
      ∫ η, shareMean a b c d u v J (tilted a b c d u v J t) η ∂prior V N :=
  integral_reading h (Large.Plane.continuous_localRatio t) fun _ _ _ => localRatio_first t h _

variable (u v J) in
theorem integral_one (h : Distinct a b c d) :
    partition (exchange (N := N) u v J) =
      ∫ η, shareMean a b c d u v J (fun _ _ => 1) η ∂prior V N := by
  have h1 := integral_reading (u := u) (v := v) (J := J) h (R := fun _ => 1) continuous_const
    (r := fun _ _ => 1) fun _ _ _ => rfl
  rw [partition]
  simpa only [one_mul] using h1

theorem shareMean_pos (h : Distinct a b c d) {r : (V → Spin N) → (V → I) → ℝ}
    (hr : Continuous fun p : (V → Spin N) × (V → I) => r p.1 p.2) (hp : ∀ η s, 0 < r η s)
    (η : V → Spin N) : 0 < shareMean a b c d u v J r η := by
  have hq : Continuous fun s : V → I => ((η,s) : (V → Spin N) × (V → I)) :=
    continuous_const.prodMk continuous_id
  have hc : Continuous fun s => shareWeight u v J a b c d η s * r η s :=
    ((continuous_shareWeight (u := u) (v := v) (J := J) h).comp hq).mul (hr.comp hq)
  exact integral_cube_pos hc fun s => mul_pos (shareWeight_pos η s) (hp η s)

variable (u v J) in
theorem partition_exchange_pos :
    0 < partition (exchange u v J : (V → Spin N) → ℝ) :=
  integral_exp_pos ((LayerBridge.Capacity.continuous_exchange u v J
    N).rexp.integrable_of_hasCompactSupport (.of_compactSpace _))

theorem mean_ratio_pos (hJ : ∀ e, 0 ≤ J e) (t : E → ℝ) :
    0 < mean (exchange u v J) (localRatio (N := N) a b u v J 0 t) := by
  have cH := (LayerBridge.Capacity.continuous_exchange u v J N).rexp
  refine zero_lt_one.trans_le ((one_le_div (partition_exchange_pos u v J)).mpr ?_)
  refine integral_mono (cH.integrable_of_hasCompactSupport (.of_compactSpace _))
    (((Large.Plane.continuous_localRatio t).mul cH).integrable_of_hasCompactSupport
      (.of_compactSpace _)) fun η => ?_
  exact le_mul_of_one_le_left (Real.exp_pos _).le
    (Large.Plane.one_le_localRatio hJ (fun _ => le_rfl) t η)

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Coupling
end
