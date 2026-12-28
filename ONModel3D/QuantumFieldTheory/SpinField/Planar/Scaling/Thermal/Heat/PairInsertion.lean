module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat.Insertion

/-! The two-leg instance of the single-bond limit supplies the
normalized moving response in the one-sided budget. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat.Insertion

open Critical Collision Filter NonGaussian QFTInfra.Foundation
open Stress (position)
open Reheat (profile)
open scoped Topology

variable {ν : State} {S : LatticeFamily} {p : RealTest} {u : ℕ → ℕ}
    {t : ℝ} {P Q : FieldLaw 2} {h : HeatedLimit ν S p (Unit.T ν) t u Q P}
    {E : SingleBond} {d : Kernel.Position}

private theorem pair_charge (a : Spacing) (d : Kernel.Position) :
    Sign.charge (Sign.neutral 1) (Collision.cell a ∘ ![d.1,d.2]) = outerWord a d := by
  change Sign.charge (Sign.append true (Sign.neutral 0)) (Collision.cell a ∘ ![d.1,d.2]) = _
  rw [Sign.charge_positive]
  have he (x : Fin 0 → Site) : Sign.charge (Sign.neutral 0) x = 1 := by simp [Sign.charge]
  rw [he,mul_one]
  rfl

theorem pair_injective (hd : d.1 ≠ d.2) : Function.Injective (![d.1,d.2] : Config 2 2) := by
  intro i k hik
  fin_cases i <;> fin_cases k <;> simp [hd,Ne.symm hd] at hik ⊢

private theorem sample_eq (h : HeatedLimit ν S p (Unit.T ν) t u Q P)
    (d : Kernel.Position) (i : ℕ) (x : ℝ × Point 2) (j : Fin 3) :
    let a := reciprocal (u i) (h.pos i)
    inserted h i (Sign.neutral 1) (Collision.cell a ∘ ![d.1,d.2]) (Collision.cell a x.2) j
      x.1 / profile P (Critical.Interaction.radius (d.1-d.2)) = Sensor.sample h d j i x := by
  have hs (a b c d : ℝ) : a * b⁻¹ * c / d = a / d * (c / b) := by ring
  simp only [inserted,pair_charge,Layer.multiplier,Sensor.sample,outerUnit]
  exact hs _ _ _ _

private theorem moving_point {a : ℕ → Spacing} (ha : Vanishing a)
    {v : Point 2} {w : ℕ → Point 2} (hw : Tendsto w atTop (𝓝 v)) :
    Tendsto (fun i => position (a i) (Collision.cell (a i) (w i))) atTop (𝓝 v) := by
  refine hw.congr_dist (squeeze_zero (fun i => dist_nonneg) (fun i => ?_) ha)
  rw [dist_comm]
  exact rounded_dist (a i) (w i)

set_option maxHeartbeats 300000 in
theorem pair_limit (he : Insertion h E) (hd : d.1 ≠ d.2)
    {x : ℝ × Point 2} (hx : x ∈ Sensor.parameter d) (j : Fin 3) :
    Tendsto (fun z : ℕ × (ℝ × Point 2) => Sensor.sample h d j z.1 z.2)
      (atTop ×ˢ 𝓝[Sensor.parameter d] x)
      (𝓝 (E 2 (Sign.neutral 1) ![d.1,d.2] x.2 x.1 / profile P (Critical.Interaction.radius (d.1-d.2)))) := by
  refine tendsto_iff_seq_tendsto.mpr fun z hz => ?_
  let y : Config 2 2 := ![d.1,d.2]
  let k (i : ℕ) := (z i).1
  let a (i : ℕ) := reciprocal (u (k i)) (h.pos (k i))
  have hv : ∀ i, x.2 ≠ y i := by
    intro i
    fin_cases i
    · exact hx.2.1
    · exact hx.2.2
  have hk : Tendsto k atTop atTop := tendsto_fst.comp hz
  have hx' : Tendsto (fun i => (z i).2) atTop (𝓝[Sensor.parameter d] x) :=
    tendsto_snd.comp hz
  have ha : Vanishing a := (vanishing_reciprocal h.strict h.pos).comp hk
  have hy : Tendsto (fun i => position (a i) ∘ (Collision.cell (a i) ∘ y)) atTop (𝓝 y) :=
    tendsto_pi_nhds.mpr fun i => (tendsto_rounded (y i)).comp
      (Ratio.tendsto_atBot_of_vanishing ha)
  have hp' := hx'.mono_right nhdsWithin_le_nhds
  have hb : Tendsto (fun i => (z i).2.1) atTop (𝓝[Set.Ici 0] x.1) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨hp'.fst_nhds,?_⟩
    exact (hx'.eventually (show ∀ᶠ q in 𝓝[Sensor.parameter d] x, q ∈ Sensor.parameter d
      from self_mem_nhdsWithin)).mono fun _ hq => hq.1
  have hr := he 2 (Sign.neutral 1) y x.2 (pair_injective hd) hv x.1 hx.1 k
    (fun i => Collision.cell (a i) ∘ y) (fun i => Collision.cell (a i) (z i).2.2)
    (fun i => (z i).2.1) hk hy (moving_point ha hp'.snd_nhds) hb j
  exact (hr.div_const (profile P (Critical.Interaction.radius (d.1-d.2)))).congr
    (fun i => sample_eq h d (k i) (z i).2 j)

theorem sensor (he : Insertion h E) (hd : d.1 ≠ d.2) : Sensor.Moving h d := by
  intro x hx j
  have ht : Tendsto (fun n : ℕ => (n,x)) atTop (atTop ×ˢ 𝓝[Sensor.parameter d] x) :=
    tendsto_id.prodMk (tendsto_const_nhdsWithin hx)
  have hl := (he.pair_limit hd hx 0).comp ht
  have hv : Sensor.density h d x.1 x.2 =
      E 2 (Sign.neutral 1) ![d.1,d.2] x.2 x.1 / profile P (Critical.Interaction.radius (d.1-d.2)) :=
    hl.limUnder_eq
  rw [hv]
  exact he.pair_limit hd hx j

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat.Insertion
