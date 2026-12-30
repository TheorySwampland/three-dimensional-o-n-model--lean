module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Offset
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Tier.Power
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Contact.Limit.Canon

/-! Identify the one-step difference of canonical layer sums with a
prescribed chain correction up to the controlled translation differences. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Balance

open Finset Filter MeasureTheory StatisticalMechanics NonGaussian Reference
open Recovery.Letter (Sensor Word)
open Recovery.Layer.Band.Tree (grouped combine)
open Stress.Fixed.Construction.Mesh.Root
open Block (width)
open Meet.Reading (Hilbert)
open Meet.Restart.Layer (translate)
open Tier (drop rule)
open Real (exp)
open scoped Classical Topology
local notation "Ω" => SpinConfiguration 2

variable {ν : ProbabilityMeasure Ω}

open Tier (Glides)
open Feedback (summed)

theorem Priced.remove {A X : Type} [Fintype A] [Fintype X] [MeasurableSpace A] [MeasurableSingletonClass A]
    {L k : ℕ} {κ δ d M d' M' : ℝ} {O : Sensor A 0 L} {p : Letters A}
    {h : Reported ν p O κ δ} {hh : Homogeneous p} {D : Sensor X 0 L} {b : X → A} {f : Payment X}
    {Z W : Hilbert p} (hz : Priced h hh D b k d M f (Z+W))
    (hw : Glides hh h.entries_pos k d' M' W) (hk : 1 ≤ k) (hM : 0 ≤ M') :
    Priced h hh D b k (min d d') (M+M') f Z := by
  obtain ⟨U,V,he,hU,hV,hN⟩ := hz.mono (min_le_left d d') le_rfl
  refine ⟨U,V + -W,?_,hU.mono le_rfl (le_add_of_nonneg_right hM),
    hV.add hk ((hw.neg hk).mono (min_le_right _ _) le_rfl),fun n hn => ?_⟩
  · rw [← add_assoc,← he,add_neg_cancel_right]
  · exact ⟨(hN n hn).1,(hN n hn).2.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hM)
      (Real.exp_pos _).le)⟩

theorem priced_step (hν : IsFreeBoundaryState betaChi ν) :
    ∃ δ₀ > (0:ℝ), ∀ κ : ℝ, 0 < κ → κ ≤ 1 → ∀ k : ℕ, 0 < k →
      ∀ (m : ℕ) (B : ℕ → ℝ), (∀ i, 0 ≤ B i) → ∃ e > (0:ℝ), ∃ N > (0:ℝ),
    ∀ {A X : Type} [Fintype A] [Fintype X] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
      {L : ℕ} {K : Channel (width m) A} {P : Sensor A 0 L} {O : Sensor A 0 (combine m L)}
      {p q : Letters A} {δ : ℝ} (h : Reported ν p O κ δ) (h' : Reported ν q P κ δ)
      (hh : Homogeneous p) (hh' : Homogeneous q) (hc : Meet.Mixing.Interior K) (hk : K.push q = p),
      Tier.Under (grouped P m) O (rule hc) → δ ≤ δ₀ → 1 ≤ L →
      Tame ν.toMeasure B (fun σ => reading L σ - ∫ τ, reading L τ ∂ν.toMeasure) →
      Tame ν.toMeasure B (fun σ => reading (combine m L) σ - ∫ τ, reading (combine m L) τ ∂ν.toMeasure) →
      ∀ {D : Sensor X 0 (combine m L)} {a : X → Word A m} {b : X → A}
        {d M : ℝ} {f : Payment X},
      Journey h hh D b (2*k) d M f (grouped P m) O a b (rule hc) direct →
      Priced h hh D b (2*k) (min d e) (M+N) f
        (summed p (Tier.layers h) - advance hh' h'.entries_pos hk (summed q (Tier.layers h'))) := by
  obtain ⟨δ₁,hδ₁,ho⟩ := offset hν
  obtain ⟨δ₂,hδ₂,hg⟩ := Tier.spin_glide hν
  obtain ⟨δ₃,hδ₃,hp⟩ := Tier.gen_potential hν
  refine ⟨min δ₁ (min δ₂ δ₃),lt_min hδ₁ (lt_min hδ₂ hδ₃),fun κ hκ hκ' k hK m B hB => ?_⟩
  obtain ⟨e,he,N,hN,hg⟩ := hg k hK m B hB
  obtain ⟨d',hd',M',_,hp⟩ := hp κ hκ hκ' B k hK
  refine ⟨e,he,N,hN,?_⟩
  intro A X _ _ _ _ _ L K P O p q δ h h' hh hh' hc hk hu hδ hL ht ht' D a b d M f hj
  obtain ⟨e₁,hδ⟩ := le_min_iff.mp hδ
  obtain ⟨e₂,e₃⟩ := le_min_iff.mp hδ
  obtain ⟨hU,h₁,_⟩ := hp h e₃ (hL.trans (Nat.le_add_left _ _)) ht'
  obtain ⟨hV,h₂,_⟩ := hp h' e₃ hL ht
  have hs := hg h hh e₂ hL ht
  obtain ⟨hpm,_,hpb⟩ := level_measurable ν (combine m L) (gen_supported (combine m L))
  obtain ⟨hqm,_,hqb⟩ := level_measurable ν L (gen_supported L)
  have hm := ho h h' hh hh' hc hk hu e₁ hj (local_spins hpm hpb) (local_spins hqm hqb) hU hV
  have hv : summed p (Tier.layers h) = truth h (gen (combine m L)) :=
    Contact.summed_canon h.entries_pos hK hd' h₁
  have hw : summed q (Tier.layers h') = truth h' (gen L) :=
    Contact.summed_canon h'.entries_pos hK hd' h₂
  rw [hv,hw]
  exact hm.remove hs (by omega) hN.le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Balance
end
