module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Packet.Restart.Basin

/-! The two finite inequalities persist when the law and the magnetic scaling exponent vary together. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Packet

open Critical MeasureTheory Reference Filter Stress
open Letter.Packet.Field
open Recovery.Letter.Restart.Symmetry (Group3)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open scoped Classical Topology

namespace Restart

variable {A : Type} [Fintype A] {m n : ℕ} {K : Channel (width m) A}
    {β : Group3 →* Equiv.Perm A} {μ : FieldLaw 2} {P Q U W : Reader A}
    {Δ a u κ δ r : ℝ}


open Letter.Packet.Sensor (D step)
open Meet.Restart (Regular)
open Stress.Fixed.Construction.Mesh.Root.Block (width_pos)

def Joint (X : ℝ → Reader A) : Prop :=
  ∀ b, Continuous (fun x : Field 2 × ℝ => ((X x.2).law x.1).mass b)

theorem constant (h : Regular U) : Joint (fun _ => U) :=
  fun b => (h b).comp continuous_fst

theorem updated {X : ℝ → Reader A} (h : Joint X) (K : Channel (width m) A) :
    Joint (fun t => step t K (X t)) := by
  have hp : 0 < (width m:ℝ) := Nat.cast_pos.mpr (width_pos m)
  have hd : Continuous (fun x : Field 2 × ℝ => D x.2 m x.1) :=
    (continuous_const.div (continuous_const.rpow continuous_snd (fun _ => Or.inl hp.ne'))
      (fun _ => (Real.rpow_pos_of_pos hp _).ne')).smul
        (((Dilation.pull (Recovery.Letter.Restart.wide m)).precomp ℝ).continuous.comp continuous_fst)
  intro b
  refine continuous_finsetSum _ fun w _ => Continuous.mul ?_ continuous_const
  refine continuous_finsetProd _ fun i _ => ?_
  exact (h (w i)).comp
    ((((Reference.translate i.val).precomp ℝ).continuous.comp hd).prodMk continuous_snd)

theorem iterates (h : Regular U) (K : Channel (width m) A) (n : ℕ) :
    Joint (fun t => (step t K)^[n] U) := by
  induction n with
  | zero => exact constant h
  | succ n ih =>
    simp only [Function.iterate_succ_apply']
    exact updated ih K

variable {I : Type*} {l : Filter I} {ν : I → FieldLaw 2} {d : I → ℝ}

theorem test {X Y : ℝ → Reader A} (hx : Joint X) (hy : Joint Y) (k : ℕ)
    (hν : Tendsto ν l (𝓝 μ)) (hd : Tendsto d l (𝓝 Δ))
    (ht : (∫ ω, Variation (signed (X Δ) (Y Δ)) ω ^ k ∂μ.toMeasure) < r) :
    ∀ᶠ i in l, (∫ ω, Variation (signed (X (d i)) (Y (d i))) ω ^ k ∂(ν i).toMeasure) < r := by
  let f := fun ω t => Variation (signed (X t) (Y t)) ω ^ k
  let bad := {i | ¬ (∫ ω, f ω (d i) ∂(ν i).toMeasure) < r}
  by_contra hn
  have : (l ⊓ Filter.principal bad).NeBot := frequently_iff_neBot.mp (not_eventually.mp hn)
  have hc : Continuous (Function.uncurry (fun ω t => -f ω t)) :=
    ((continuous_finsetSum _ fun b _ => ((hx b).sub (hy b)).abs).pow k).neg
  have hb (ω t) : ‖-f ω t‖ ≤ (2:ℝ)^k := by
    unfold f
    rw [norm_neg,norm_pow,Real.norm_of_nonneg (variation_nonneg _ _)]
    exact pow_le_pow_left₀ (variation_nonneg _ _) (discrepancy _ _) _
  have he : (∫ ω, -f ω Δ ∂μ.toMeasure) ≤ -r := by
    refine minimum (l := l ⊓ Filter.principal bad) (hν.mono_left inf_le_left)
      (hd.mono_left inf_le_left) hc hb fun ε hε => ?_
    refine eventually_inf_principal.mpr (.of_forall fun i hi => ?_)
    rw [integral_neg]
    exact (neg_le_neg (le_of_not_gt hi)).trans (le_add_of_nonneg_right hε.le)
  rw [integral_neg,neg_le_neg_iff] at he
  exact ht.not_ge he

theorem Basin.eventually (h : Basin μ Δ K U δ) (hu : Regular U)
    (hν : Tendsto ν l (𝓝 μ)) (hd : Tendsto d l (𝓝 Δ)) :
    ∀ᶠ i in l, Basin (ν i) (d i) K U δ := by
  obtain ⟨n,ε,hε,hc,he⟩ := h
  have h₁ := iterates hu K (n+1)
  have h₂ := iterates hu K (n+1+1)
  have ht := test h₁ (constant hu) 1 hν hd (r := δ-3*ε)
  simp only [pow_one] at ht
  filter_upwards [ht hc,test h₂ h₁ 2 hν hd he] with i hi hi'
  exact ⟨n,ε,hε,hi,hi'⟩

end Restart

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Packet
end
