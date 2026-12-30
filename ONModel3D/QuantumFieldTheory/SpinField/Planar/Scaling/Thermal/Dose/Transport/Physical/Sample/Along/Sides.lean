module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Sample.Along.Cross

/-! Each annular half may travel independently in a transverse
direction. The intervening sources are charged only at the two
central mirrors and may be tested against arbitrary bounded phases. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Sample.Along

open Filter MeasureTheory StatisticalMechanics
open NonGaussian (betaChi)
open Stiffness.Markov (upper lower)
open QFTInfra.LatticeMaximalCorrelation (Normal IsLocalL2 translate)
open Stress.Fixed.Construction.Transfer (reflect)
open scoped Topology

local notation "Ω" => SpinConfiguration 2

variable {ν : ProbabilityMeasure Ω} (hν : IsFreeBoundaryState betaChi ν)
    {ι : Type*} {U : Ultrafilter ι} {a : ι → ℝ}
    {k j : Fin 3} {l u : ι → ℤ} {d B : ℝ}
    {F G : ι → Ω → ℂ} {r : ℝ → ι → ℤ}

variable {n : ℤ} {A D : Set Site} {Z : Ω → ℝ} {X : Ω → ℂ}

structure Phase (A : Set Site) (X : Ω → ℂ) : Prop where
  continuous : Continuous X
  bound : ∀ σ, ‖X σ‖ ≤ 1
  support : DependsOn X A

theorem Phase.fly (h : Phase A X) (j : Fin 3) (n : ℤ)
    (hs : ∀ z ∈ A, Pi.single j (2*n) + z ∈ D) :
    Phase D (fun σ => X (flight j n σ)) :=
  ⟨h.continuous.comp (continuous_flight j n),fun _ => h.bound _,
    fun _ _ he => h.support fun _ hz => he _ (hs _ hz)⟩

structure Cost (ν : ProbabilityMeasure Ω) (k : Fin 3) (n : ℤ) (A : Set Site)
    (B : ℝ) (Z : Ω → ℝ) : Prop where
  continuous : Continuous Z
  nonneg : ∀ σ, 0 ≤ Z σ
  support : DependsOn Z A
  bound : reflect (Normal.axis k) ν.toMeasure (2*n) Z Z ≤ B

theorem Cost.supported (hZ : Cost ν k n A B Z)
    (hc : Continuous X) (hs : DependsOn X A) (hb : ∀ σ, ‖X σ‖ ≤ Z σ) :
    Supported ν k n A B X := by
  refine ⟨hc,fun T ht => ?_⟩
  have hm := T.continuous.comp hc
  refine ⟨⟨hm.measurable,hm.memLp_of_hasCompactSupport (.of_compactSpace _),
    fun _ _ he => congrArg T (hs he)⟩,?_⟩
  let v (σ : Ω) := σ ∘ (Normal.axis k).mirror (2*n)
  have hv : Continuous v := continuous_pi fun _ => continuous_apply _
  have h₁ := (hm.mul (hm.comp hv)).integrable_of_hasCompactSupport
    (.of_compactSpace _) (μ := ν.toMeasure)
  have h₂ := (hZ.continuous.mul (hZ.continuous.comp hv)).integrable_of_hasCompactSupport
    (.of_compactSpace _) (μ := ν.toMeasure)
  refine le_trans (integral_mono h₁ h₂ fun σ => ?_) hZ.bound
  refine (le_abs_self _).trans ?_
  rw [abs_mul]
  exact mul_le_mul ((ht _).trans (hb σ)) ((ht _).trans (hb (v σ)))
    (abs_nonneg _) (hZ.nonneg _)

theorem Cost.weight (hZ : Cost ν k n A B Z) (h : Phase A X) :
    Supported ν k n A B (fun σ => (Z σ:ℂ)*X σ) := by
  refine hZ.supported ((Complex.continuous_ofReal.comp hZ.continuous).mul h.continuous)
    (fun _ _ he => congrArg₂ (· * ·) (congrArg Complex.ofReal (hZ.support he)) (h.support he)) ?_
  intro σ
  rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (hZ.nonneg σ)]
  exact mul_le_of_le_one_right (hZ.nonneg _) (h.bound _)

theorem Phase.supported (h : Phase A X) (hb : 1 ≤ B) :
    Supported ν k n A B X := by
  have hz : Cost ν k n A B (fun _ => 1) :=
    ⟨continuous_const,fun _ => zero_le_one,fun _ _ _ => rfl,by simpa [reflect] using hb⟩
  exact hz.supported h.continuous h.support h.bound

include hν in
theorem left_cross (hkj : k ≠ j) (hd : 0 < d) (hb : 0 ≤ B)
    (ha : Tendsto a (U : Filter ι) (𝓝 0)) (hp : ∀ᶠ i in (U : Filter ι), 0 < a i)
    (hg : Tendsto (fun i => a i * ((u i:ℝ)-l i)) (U : Filter ι) (𝓝 d))
    (h : ∀ᶠ i in (U : Filter ι), Supported ν k (l i) (lower k (l i)) B (F i) ∧
      Supported ν k (u i) (upper k (u i)) B (G i))
    (hr : ∀ t, Tendsto (fun i => 2*a i*r t i) (U : Filter ι) (𝓝 t)) :
    Line (U : Filter ι) (fun t i =>
      ∫ σ, G i σ * F i (flight j (r t i) σ) ∂ν.toMeasure) := by
  let s (t : ℝ) (i : ι) := -r (-t) i
  have hs (t : ℝ) : Tendsto (fun i => 2*a i*s t i) (U : Filter ι) (𝓝 t) := by
    simpa only [s,Int.cast_neg,mul_neg,neg_neg] using (hr (-t)).neg
  refine ((cross hν hkj hd hb ha hp hg h hs).scale (-1)).congr fun t => ?_
  filter_upwards [h] with i hi
  have hm := (NonGaussian.Threshold.reflected hν).1.stationary (Pi.single j (2*r t i))
  change (∫ σ, F i σ * G i (flight j (s (-1*t) i) σ) ∂ν.toMeasure) = _
  have hc := hi.1.1.mul (hi.2.1.comp (continuous_flight j (s (-1*t) i)))
  have he := integral_map hm.aemeasurable hc.measurable.aestronglyMeasurable
  rw [hm.map_eq] at he
  refine he.trans (integral_congr_ae (.of_forall fun σ => ?_))
  change F i (flight j (r t i) σ) * G i (flight j (s (-1*t) i) (flight j (r t i) σ)) = _
  rw [neg_one_mul,show s (-t) i = -r t i by simp [s],flight_inverse,mul_comm]

include hν in
theorem rectangle {Z : ι → Ω → ℝ} (hkj : k ≠ j) (hd : 0 < d) (hb : 1 ≤ B)
    (ha : Tendsto a (U : Filter ι) (𝓝 0)) (hp : ∀ᶠ i in (U : Filter ι), 0 < a i)
    (hg : Tendsto (fun i => a i * ((u i:ℝ)-l i)) (U : Filter ι) (𝓝 d))
    (h : ∀ᶠ i in (U : Filter ι),
      0 ≤ l i ∧ l i ≤ u i ∧ Cost ν k (l i) (lower k (l i)) B (Z i) ∧
      Cost ν k (-l i) (upper k (-l i)) B (Z i) ∧
      Phase (upper k (u i)) (F i) ∧ Phase (lower k (-u i)) (G i))
    (hr : ∀ t, Tendsto (fun i => 2*a i*r t i) (U : Filter ι) (𝓝 t)) :
    Rectangle (U : Filter ι) (fun x y i =>
      ∫ σ, (Z i σ:ℂ) * F i (flight j (r x i) σ) * G i (flight j (r y i) σ) ∂ν.toMeasure) := by
  constructor
  · intro y
    refine (cross hν hkj hd (zero_le_one.trans hb) ha hp hg
      (F := fun i σ => (Z i σ:ℂ) * G i (flight j (r y i) σ)) (G := F) ?_ hr).congr ?_
    · filter_upwards [h] with i hi
      obtain ⟨hp,hl,h₁,_,hf,hg⟩ := hi
      refine ⟨h₁.weight (hg.fly _ _ ?_),hf.supported hb⟩
      intro z hz
      change z k ≤ -u i at hz
      change (_ + z : Site) k ≤ l i
      rw [Pi.add_apply,Pi.single_eq_of_ne hkj,zero_add]
      omega
    exact fun _ => .of_forall fun _ => integral_congr_ae (.of_forall fun _ => mul_right_comm ..)
  intro x
  have hg' : Tendsto (fun i => a i * (((-l i:ℤ):ℝ)-(-u i:ℤ))) (U : Filter ι) (𝓝 d) := by
    simpa only [Int.cast_neg,neg_sub_neg] using hg
  refine left_cross hν hkj hd (zero_le_one.trans hb) ha hp hg'
    (F := G) (G := fun i σ => (Z i σ:ℂ) * F i (flight j (r x i) σ)) ?_ hr
  filter_upwards [h] with i hi
  obtain ⟨hp,hl,_,h₂,hf,hg⟩ := hi
  refine ⟨hg.supported hb,h₂.weight (hf.fly _ _ ?_)⟩
  intro z hz
  change u i ≤ z k at hz
  change -l i ≤ (_ + z : Site) k
  rw [Pi.add_apply,Pi.single_eq_of_ne hkj,zero_add]
  omega

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Sample.Along
