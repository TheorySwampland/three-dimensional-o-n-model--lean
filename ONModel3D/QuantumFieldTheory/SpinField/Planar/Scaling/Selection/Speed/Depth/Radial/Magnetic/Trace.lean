module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Nearby.Weight
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Extension.Kernel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Stationary.Step
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Visit

/-! Undo the positive coordinate weights of an analytic table.
The resulting real table recognizes the stationary arcs and recovers
the realized letter law at nearby zeros. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Trace

open BoundedContinuousFunction Filter MeasureTheory Module Reference
open Chain.Scale
open Residue Residue.Fixed
open UniqueCFT.Rigidity.Arc (complexSeries scalar)
open scoped Topology Classical Chain.Scale.Nearby

variable {A ι X : Type} [Fintype ι] [NormedAddCommGroup X] [NormedSpace ℝ X]
  (b : Basis ι ℝ X) {c : Letter.Pattern A → ℝ} {Z : (ι → ℝ) → Nearby.TableSpace A}

/-- Divide by the coordinate weights and move from basis coordinates to the parameter space. -/
def table (c : Letter.Pattern A → ℝ) (Z : (ι → ℝ) → Nearby.TableSpace A) :
    X → Table A :=
  fun y S x => Z (b.equivFunL y) ⟨S,x⟩ / c ⟨S,x⟩

theorem analytic (hZ : AnalyticAt ℝ Z 0) (x : Letter.Pattern A) :
    AnalyticAt ℝ (fun y => table b c Z y x.1 x.2) 0 := by
  let L : Nearby.TableSpace A →L[ℝ] ℝ := (c x)⁻¹ • evalCLM ℝ x
  have hL (T : Nearby.TableSpace A) : L T = T x / c x := by
    change (c x)⁻¹ * T x = T x / c x
    rw [div_eq_mul_inv,mul_comm]
  have hz : AnalyticAt ℝ (L ∘ Z) 0 := (L.analyticAt (Z 0)).comp hZ
  have h := hz.comp_of_eq (b.equivFunL.toContinuousLinearMap.analyticAt 0) (map_zero _)
  change AnalyticAt ℝ (fun y => L (Z (b.equivFunL y))) 0 at h
  simpa only [table,hL] using h

section
variable [DecidableEq ι] {F : ι → MvPowerSeries ι ℝ}
  {P : Letter.Pattern A → MvPowerSeries ι ℝ}

/-- Comparing one coefficient only requires the force to vanish up to that degree. -/
theorem coeff (hZ : AnalyticAt ℝ Z 0)
    (hI : ∀ x, complexSeries ι (MvPowerSeries.C (c x) * P x) - scalar (fun v => Z v x) ∈
      forceIdeal (fun i => complexSeries ι (F i)))
    {γ : ℝ → X} {v : FormalMultilinearSeries ℝ ℝ X} {a : Terminal.Arc ι}
    {t : ℕ → Nearby.TableSpace A}
    (hγ : HasFPowerSeriesAt γ v 0) (h₀ : γ 0 = 0) (ha : IsLocalHom a)
    (hrep : Represents a (chart b v))
    (ht : Expands ((Z ∘ b.equivFunL) ∘ γ) t) (k : ℕ)
    (hk : ∀ i, ∀ j ≤ k, PowerSeries.coeff j (a (complexSeries ι (F i))) = 0)
    (x : Letter.Pattern A) :
    (c x : ℂ) * PowerSeries.coeff k (a (complexSeries ι (P x))) = (t k x : ℂ) := by
  let J : Nearby.TableSpace A →L[ℝ] ℝ := evalCLM ℝ x
  have hz : AnalyticAt ℝ (fun z => Z z x) 0 := by
    change AnalyticAt ℝ (J ∘ Z) 0
    exact (J.analyticAt (Z 0)).comp hZ
  obtain ⟨w,hw⟩ := hz
  have hw' : HasFPowerSeriesAt (fun z => Z z x) w ((b.equivFunL ∘ γ) 0) := by
    rwa [Function.comp_apply,h₀,map_zero]
  have hW := (Restriction.expands_coeff (hw'.comp (chart_series b hγ))).unique
    (ht.map (evalCLM ℝ x)) .rfl
  have he := Extension.same_iff.mp (hI x) a ha k hk
  have hC : a (complexSeries ι (MvPowerSeries.C (c x))) = PowerSeries.C (c x : ℂ) := by
    change a (MvPowerSeries.map (algebraMap ℝ ℂ) (MvPowerSeries.C (c x))) = _
    rw [MvPowerSeries.map_C]
    exact a.commutes _
  rw [map_mul (complexSeries ι),map_mul a,hC,PowerSeries.coeff_C_mul,
    scalar_coeff ha hrep (chart_zero b hγ h₀) hw,hW] at he
  exact he

/-- After division by the weights, the analytic extension and the formal
pattern probabilities have the same coefficients on every stationary arc. -/
theorem recognizes [Fintype A] (hc : ∀ x, 0 < c x) (hZ : AnalyticAt ℝ Z 0)
    (hI : ∀ x, complexSeries ι (MvPowerSeries.C (c x) * P x) - scalar (fun v => Z v x) ∈
      forceIdeal (fun i => complexSeries ι (F i))) :
    Letter.Stationary.Recognizes b F P (table b c Z) := by
  intro γ v hγ h₀ a ha hrep hF x
  have hz₀ : (b.equivFunL ∘ γ) 0 = 0 := by rw [Function.comp_apply,h₀,map_zero]
  have hz : AnalyticAt ℝ ((Z ∘ b.equivFunL) ∘ γ) 0 :=
    hZ.comp_of_eq (chart_series b hγ).analyticAt hz₀
  obtain ⟨t,ht⟩ := expands_of_analytic hz
  let L : Nearby.TableSpace A →L[ℝ] ℝ := (c x)⁻¹ • evalCLM ℝ x
  have hL (z : Nearby.TableSpace A) : L z = z x / c x := by
    change (c x)⁻¹ * z x = z x / c x
    rw [div_eq_mul_inv,mul_comm]
  refine ⟨fun n => t n x / c x,?_,?_⟩
  · have h' : Expands (fun r => L (Z (b.equivFunL (γ r)))) (fun n => L (t n)) := ht.map L
    simpa only [table,hL] using h'
  intro n
  have he := coeff b hZ hI hγ h₀ ha hrep ht n (fun i k _ => by rw [hF i,map_zero]) x
  rw [Complex.ofReal_div,eq_div_iff (Complex.ofReal_ne_zero.mpr (hc x).ne')]
  exact (mul_comm _ _).trans he
end

variable [Fintype A] [MeasurableSpace A] [TopologicalSpace A] [DiscreteTopology A]
  [BorelSpace A] {H σ : Type*} [NormedAddCommGroup H]
  {m : ℕ} {K : Channel m A} {D : Detector A X}
  {f : X → H} {sensor : X → Reader A} {src : X → Source}
  {l : Filter σ} {x : σ → X}

/-- The same neighborhood controls every finite pattern, so the equality
holds in the entire weighted table space. -/
theorem eventually_table (hc : ∀ w, 0 < c w) (hc' : ∀ w, c w ≤ 1)
    (Φ : Family K D f sensor src (table b c Z))
    (hx : Tendsto x l (𝓝 0)) (hf : ∀ᶠ s in l, f (x s) = 0) :
    ∀ᶠ s in l, Z (b.equivFunL (x s)) = Nearby.table c hc hc' (Φ.letter (x s)) := by
  filter_upwards [Φ.visit hx hf] with s hs
  ext w
  rw [Nearby.table_apply,Letter.frequency,hs.1.letter.table,table,mul_comm,
    div_mul_cancel₀ _ (hc w).ne']

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Trace
end
