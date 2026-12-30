module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Insertion.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Insertion.Scale
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat.Rescale
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Field

/-! Moving data of an insertion on a rescaled mesh. The scale is chosen so
that the dose is good and all points lie in the unit cube. The units, the
positions and the doses converge to values given by the scale. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Insertion

open Critical Collision Filter MeasureTheory NonGaussian QFTInfra.Foundation
open StatisticalMechanics.PhaseDiagram (LatticeBond)
open Stress (position)
open Exterior hiding insertion truncate
open scoped Topology

variable {ν : State} {S : LatticeFamily} {p : RealTest} {hS : IsRawField S} {u : ℕ → ℕ} {t : ℝ}
    {P Q : FieldLaw 2} {n : ℕ}

/-- Mesh index, magnetic sites, bond site and extra dose. -/
abbrev Data (n : ℕ) := ℕ × (Fin n → Site) × Site × ℝ

/-- Data near a separated configuration, a bond position and a dose. -/
def near (h : HeatedLimit ν S p (Unit.T ν) t u Q P) (y : Config 2 n) (v : Point 2) (w : ℝ) :
    Filter (Data n) :=
  comap (fun d => (d.1,position (reciprocal (u d.1) (h.pos d.1)) ∘ d.2.1,
    position (reciprocal (u d.1) (h.pos d.1)) d.2.2.1,d.2.2.2))
      (atTop ×ˢ (𝓝 y ×ˢ (𝓝 v ×ˢ 𝓝[Set.Ici 0] w)))

instance (h : HeatedLimit ν S p (Unit.T ν) t u Q P) (y : Config 2 n) (v : Point 2) (w : ℝ) :
    (near h y v w).IsCountablyGenerated := by
  unfold near
  infer_instance

theorem near_iff (h : HeatedLimit ν S p (Unit.T ν) t u Q P) {y : Config 2 n} {v : Point 2} {w : ℝ}
    {I : Type} {l : Filter I} {a : I → Data n} :
    Tendsto a l (near h y v w) ↔ Tendsto (fun i => (a i).1) l atTop ∧
      Tendsto (fun i => position (reciprocal (u (a i).1) (h.pos (a i).1)) ∘ (a i).2.1) l (𝓝 y) ∧
      Tendsto (fun i => position (reciprocal (u (a i).1) (h.pos (a i).1)) (a i).2.2.1) l (𝓝 v) ∧
      Tendsto (fun i => (a i).2.2.2) l (𝓝[Set.Ici 0] w) := by
  unfold near
  rw [tendsto_comap_iff,tendsto_prod_iff',tendsto_prod_iff',tendsto_prod_iff']
  rfl

theorem limit_comp {f : ℕ → FieldLaw 2} (h : HasFieldLimit atTop f Q) {k : ℕ → ℕ}
    (hk : Tendsto k atTop atTop) : HasFieldLimit atTop (f ∘ k) Q :=
  ⟨h.1.comp hk,fun n w => ⟨(h.2 n w).1,fun _ => (h.2 n w).2.1 _,(h.2 n w).2.2.comp hk⟩⟩

/-- A scale with a good dose above any given size. -/
theorem good_scale {G : Set ℝ} (hG : Dense G) {c q B : ℝ} (hc : 0 < c) (hq : 0 < q) (hB : 0 < B) :
    ∃ s : ℝ, B < s ∧ c * s^q ∈ G := by
  have hlt : c * B^q < c * (B+1)^q := mul_lt_mul_of_pos_left
    (Real.rpow_lt_rpow hB.le (lt_add_one B) hq) hc
  obtain ⟨g,hg,hg'⟩ := hG.exists_between hlt
  have hg₀ : 0 < g := (by positivity : 0 < c * B^q).trans hg'.1
  have hs : ((g/c)^q⁻¹)^q = g/c := Real.rpow_inv_rpow (by positivity) hq.ne'
  refine ⟨(g/c)^q⁻¹,?_,?_⟩
  · refine (Real.rpow_lt_rpow_iff hB.le (by positivity) hq).mp ?_
    rw [hs,lt_div_iff₀ hc,mul_comm]
    exact hg'.1
  rw [hs,mul_div_cancel₀ _ hc.ne']
  exact hg

/-- Everything needed on the rescaled mesh, along a subsequence. -/
theorem Base.prepare (b : Base ν S hS p) (h : HeatedLimit ν S p (Unit.T ν) t u Q P)
    {Δ e s : ℝ} (hd : Bond.Detected Q Δ e) (hs : 0 < s) (ht : 0 < t) {k : ℕ}
    {y : Config 2 (k+k)} {v : Point 2} {w : ℝ} (j : Fin 3) {a : ℕ → Data (k+k)}
    (ha : Tendsto a atTop (near h y v w)) :
    ∃ (φ N : ℕ → ℕ) (hN : ∀ i, 0 < N i), StrictMono φ ∧ b.Mesh Q N hN ∧
      Approach (q := 1) N hN (fun _ => s⁻¹ • v) (fun _ => j) (fun i => s⁻¹ • y i)
        (fun i _ => ((a (φ i)).2.2.1,j))
        (fun i => position (reciprocal (N i) (hN i)) ∘ (a (φ i)).2.1) ∧
      (∀ᶠ i in atTop, 0 ≤ (t + (a (φ i)).2.2.2) *
        (Unit.T ν (N i) / Unit.T ν (u (a (φ i)).1))) ∧
      Tendsto (fun i => (t + (a (φ i)).2.2.2) * (Unit.T ν (N i) / Unit.T ν (u (a (φ i)).1)))
        atTop (𝓝 ((t+w) * s^(3-e))) ∧
      Tendsto (fun i => ((probeUnit ν S p (reciprocal (u (a (φ i)).1) (h.pos _))).val /
        (probeUnit ν S p (reciprocal (N i) (hN i))).val)^(k+k) *
          (Unit.p ν (N i) / Unit.p ν (u (a (φ i)).1))) atTop
        (𝓝 ((s^(-Δ))^(k+k) * s^(-e))) := by
  obtain ⟨hk,hy,hv,hb⟩ := (near_iff h).mp ha
  have hu := h.strict.tendsto_atTop.comp hk
  obtain ⟨M,hM,hMt,hMs⟩ := Heat.rescaled_integer hu hs
  obtain ⟨φ₁,hφ₁,h₁⟩ := strictMono_subseq_of_tendsto_atTop hu
  obtain ⟨φ₂,hφ₂,h₂⟩ := strictMono_subseq_of_tendsto_atTop (hMt.comp hφ₁.tendsto_atTop)
  let φ := φ₁ ∘ φ₂
  have hφ : StrictMono φ := hφ₁.comp hφ₂
  let U (i : ℕ) := u (a (φ i)).1
  let N (i : ℕ) := M (φ i)
  have hU : ∀ i, 0 < U i := fun i => h.pos _
  have hN : ∀ i, 0 < N i := fun i => hM _
  have hUs : StrictMono U := h₁.comp hφ₂
  have hc := limit_comp h.critical (hk.comp hφ.tendsto_atTop)
  obtain ⟨hl,hm,hp,hT⟩ := b.recovers.moving_units b.free b.nonzero (hup := hU) hUs hc hd hs hN
    (hMs.comp hφ.tendsto_atTop)
  have hratio : Tendsto (fun i => (U i:ℝ) / N i) atTop (𝓝 s⁻¹) := by
    refine ((hMs.comp hφ.tendsto_atTop).inv₀ hs.ne').congr fun i => ?_
    simp only [Function.comp_apply,inv_div]
    rfl
  have hpos (i : ℕ) (x : Site) : position (reciprocal (N i) (hN i)) x =
      ((U i:ℝ) / N i) • position (reciprocal (U i) (hU i)) x := by
    have h₀ : (U i:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hU i).ne'
    funext l
    simp only [position,Pi.smul_apply,smul_eq_mul]
    change (N i:ℝ)⁻¹ * (x l:ℝ) = (U i:ℝ) / N i * ((U i:ℝ)⁻¹ * (x l:ℝ))
    field_simp
  have hbφ := hb.comp hφ.tendsto_atTop
  have hb₀ := tendsto_nhdsWithin_iff.mp hbφ
  refine ⟨φ,N,hN,hφ,⟨h₂,hl⟩,⟨⟨fun _ _ => rfl,?_⟩,?_⟩,?_,?_,?_⟩
  · refine tendsto_pi_nhds.mpr fun l => ?_
    refine (hratio.smul (hv.comp hφ.tendsto_atTop)).congr fun i => ?_
    exact (hpos i _).symm
  · refine tendsto_pi_nhds.mpr fun l => ?_
    refine (hratio.smul (tendsto_pi_nhds.mp (hy.comp hφ.tendsto_atTop) l)).congr fun i => ?_
    exact (hpos i _).symm
  · filter_upwards [hb₀.2] with i hi
    exact mul_nonneg (add_nonneg ht.le hi) (div_nonneg (Unit.T_pos b.free (hN i)).le
      (Unit.T_pos b.free (hU i)).le)
  · exact (hb₀.1.const_add t).mul hT
  refine (((hm.congr fun i => ?_).pow (k+k)).mul hp)
  rw [Bond.b,Bond.b,dite_eq_left (hN i),dite_eq_left (hU i),div_inv_eq_mul,mul_comm,
    ← div_eq_mul_inv]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Insertion
