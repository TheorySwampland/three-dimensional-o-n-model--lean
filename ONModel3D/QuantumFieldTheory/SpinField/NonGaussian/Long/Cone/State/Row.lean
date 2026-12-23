module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.State.Entry
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Recover.Entrance

/-! Sum the survival over all parent entrances. An entrance with large relative damage is charged to its damage, all others obey the estimate for single states. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.State

open Budget MeasureTheory Filter
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Height
open Height.Wave hiding Table
open Height.Experiment
open Bridge Threshold
open scoped ENNReal Topology Classical

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {Λ : Finset Site} {p : Long.Layer}
  {q : ↥Λ → ℝ} {a : ↥Λ} {V c A d ρ ε : ℝ} {j ℓ M L N : ℕ} {ω : Table} {z : Long.Stage Λ} {r : ℕ → ℕ}

theorem survival_row (hν : IsFreeBoundaryState betaChi ν) (hV : 0 ≤ V)
    (h₀ : 0 ≤ q) (h₁ : q ≤ 1) :
    p.survival ν V c j ℓ q a ω ≤ ENNReal.ofReal ((arrive p q a).row p.s.v) := by
  rw [Arrival.row,ENNReal.ofReal_sum_of_nonneg fun b _ => response_nonneg _ _ _ _]
  refine (Finset.sum_le_sum fun b _ => ?_).trans
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ (p.panel Λ)) fun _ _ _ => zero_le)
  rw [Marked.law_total _ _ _ _ (p.measurable_damping ν V c j ℓ ω b)]
  have hs : ∀ᵐ t ∂Marked.law (freeGraph betaChi_pos.le Λ) q a b,
      p.damping ν V c j ℓ ω b (t 0) ≤ 1 := by
    refine (Marked.law_bound _ _ _ h₀).mono fun t ht => ?_
    refine ENNReal.ofReal_le_one.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr ?_))
    refine Finset.sum_nonneg fun i _ => mul_nonneg hV (div_nonneg ?_ (Layer.unit_pos hν _ _).le)
    exact Finset.sum_nonneg fun y _ => sub_nonneg.mpr ((ht.2.trans h₁) y)
  refine (lintegral_mono_ae hs).trans_eq ?_
  rw [lintegral_one]
  exact Marked.law_mass _ a b h₀

/-- The estimate for single states, in the form used below. -/
def Good (ν : ProbabilityMeasure (SpinConfiguration 2)) (ρ ε : ℝ) (M : ℕ) (r : ℕ → ℕ) (v m : ℕ)
    (V c A : ℝ) : Prop :=
  ∀ S : Arrival, S.Ready M v → S.Wide r v → S.Small ν ρ v ε → ∀ e : Space, ‖e‖ = 1 →
    S.survive ν v V c m e ≤ ENNReal.ofReal (A * S.row v)

theorem Good.pay (h : Good ν ρ ε M r p.s.v (j-ℓ) V c A) (hν : IsFreeBoundaryState betaChi ν)
    (hV : 0 ≤ V) (hε : 0 < ε) (hp : p.Valid) (hℓ : ℓ ≤ j)
    (hi : Height.Local.Intact q p.anchor (M*2^p.s.v))
    (ho : a.val ∉ Bridge.Prediction.region p.anchor (M*2^p.s.v))
    (hw : Bridge.Prediction.region p.anchor (r p.s.v) ⊆ Λ) (ω : Table) :
    p.survival ν V c j ℓ q a ω ≤ ENNReal.ofReal (A * (arrive p q a).row p.s.v) +
      ENNReal.ofReal (1/(ε*Margin.bulk ν p.s.v)) * (arrive p q a).loss ν ρ p.s.v := by
  let S := arrive p q a
  have hk := (Margin.bulk_pos hν p.s.v).ne'
  have hb := mul_pos hε (Margin.bulk_pos hν p.s.v)
  have hr := survival_row (p := p) (c := c) (j := j) (ℓ := ℓ) (ω := ω) (a := a) hν hV hi.nonneg hi.upper
  have hn : 0 ≤ S.row p.s.v := Finset.sum_nonneg fun b _ => response_nonneg _ _ _ _
  rcases hn.eq_or_lt with hz|hz
  · change p.survival .. ≤ ENNReal.ofReal (S.row p.s.v) at hr
    rw [← hz,ENNReal.ofReal_zero] at hr
    exact hr.trans zero_le
  by_cases hs : S.Small ν ρ p.s.v ε
  · exact ((survival_le hp hℓ V c q a ω).trans (h S ⟨hi,ho,hz⟩ hw hs _ (mem_sphere_zero_iff_norm.mp (Normal.direction _).property))).trans le_self_add
  refine (hr.trans ?_).trans le_add_self
  have hl := (not_le.mp hs).le
  refine le_trans (le_of_eq ?_) (mul_le_mul_right hl _)
  rw [← ENNReal.ofReal_mul (by positivity)]
  congr 1
  change S.row p.s.v = _
  field_simp

theorem cone_row (hz : z.Valid) (hν : IsFreeBoundaryState betaChi ν) (hf : z.Full d)
    (hd : 0 < d) (hK : (M:ℝ)+2 ≤ z.K) (hR : Height.Local.Room Λ L N M)
    (hT : z.ends = Crossing.ends Λ L (2^N)) (hv : z.s.v ≤ N)
    (hs : ∀ x ∈ z.ends, ¬z.hit x z.start) (hV : 0 ≤ V) (hA : 0 ≤ A) (hε : 0 < ε)
    (hℓ : ℓ ≤ j) (h : Good ν ρ ε M r z.s.v (j-ℓ) V c A)
    (hw : ∀ x ∈ z.ends, Bridge.Prediction.region x.val (r z.s.v) ⊆ Λ) :
    z.cone ν V c j ℓ ≤ ENNReal.ofReal (A/d) * z.incomingMass +
      ENNReal.ofReal (1/(ε*Margin.bulk ν z.s.v)) * z.sum (z.lossRow ν ρ) := by
  rw [hz.incoming,← Stage.sum_scale (Stage.known_start z),← Stage.sum_scale (Stage.known_loss z ν ρ),
    ← Stage.sum_add ((Stage.known_start z).smul _)]
  refine sum_near hs fun x hx e q hq hn => ?_
  obtain ⟨i,hi,hj⟩ := hn
  have hint := hq.intact hT hR hx hv (by linarith only [hK])
  have hpay := fun ω => Good.pay (p := z.layer x) (q := q) (a := e.val.2) h hν hV hε
    (hz.layer x) hℓ hint (near_outside hK hi hj) (hw x hx) ω
  have hrow := hf.row_le hd hx hq e.val.2
  rw [Marked.row_one _ q _ _ hq.1] at hrow
  let W := ∫⁻ ω, z.prior x e ω ∂law
  let D := (arrive (z.layer x) q e.val.2).loss ν ρ z.s.v
  calc
    z.coneRow ν V c j ℓ x e q ≤ ∫⁻ ω, z.prior x e ω * (ENNReal.ofReal (A *
        (arrive (z.layer x) q e.val.2).row z.s.v) +
          ENNReal.ofReal (1/(ε*Margin.bulk ν z.s.v)) * D) ∂law :=
      lintegral_mono fun ω => mul_le_mul_right (hpay ω) _
    _ = W * (ENNReal.ofReal A * ENNReal.ofReal ((arrive (z.layer x) q e.val.2).row z.s.v) +
          ENNReal.ofReal (1/(ε*Margin.bulk ν z.s.v)) * D) := by
      rw [lintegral_mul_const _ (hz.old x e).1,ENNReal.ofReal_mul hA]
    _ ≤ W * (ENNReal.ofReal A * (ENNReal.ofReal (1/d) *
          row (freeGraph betaChi_pos.le Λ) q e.val.2 (z.parentSet x) 1) +
          ENNReal.ofReal (1/(ε*Margin.bulk ν z.s.v)) * D) :=
      mul_le_mul_right (add_le_add (mul_le_mul_right hrow _) le_rfl) _
    _ = _ := by
      rw [← mul_assoc (ENNReal.ofReal A),← ENNReal.ofReal_mul hA,mul_one_div,mul_add,
        mul_left_comm W,mul_left_comm W]
      rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.State
end
