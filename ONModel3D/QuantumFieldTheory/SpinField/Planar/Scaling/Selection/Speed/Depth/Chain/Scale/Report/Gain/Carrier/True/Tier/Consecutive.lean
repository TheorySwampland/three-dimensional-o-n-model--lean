module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Tier.Ascent
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Tier.Power
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Couple.Shift
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Contact.Limit.Canon
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Adjacent true potentials in the layer representation. The same
canonical layers supply the potential, its exponential estimate and
the exact relation to the preceding block posterior. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Tier

open Finset MeasureTheory StatisticalMechanics NonGaussian Reference
open StatisticalMechanics.PhaseDiagram.Pressure (box_mem_iff)
open Recovery.Letter (Sensor)
open Recovery.Layer.Band.Tree (grouped combine)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Meet.Reading (Hilbert)
open Meet.Restart.Layer (translate)
open Feedback (summed)
open Real (exp)
open scoped Classical
local notation "Ω" => SpinConfiguration 2

/-- Group the three differences by their displacement in the unit box. -/
theorem Glides.shifts {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] {p : Letters A}
    {hp : ∀ S x, 0 < entries p S x} {k : ℕ} {d D : ℝ} {V : Hilbert p} {hh : Homogeneous p}
    (h : Glides hh hp (2*k) d D V) (hk : 1 ≤ k) (hd : 0 < d) :
    Couple.Shifts hh (2*k) (d/2) (3*D*exp d*(1-exp (-(d/2)))⁻¹) V := by
  obtain ⟨c,B,hB,he⟩ := h
  have hD := (hB 0).nonneg
  have hu (j : Fin 3) : Pi.single j (1:ℤ) ∈ box 1 := by
    refine (box_mem_iff _ _).mpr fun i => ?_
    by_cases h : i = j
    · subst i
      simp
    · simp [Pi.single_eq_of_ne h]
  let e (j : Fin 3) : ↥(box 1) := ⟨Pi.single j 1,hu j⟩
  let F (u : ↥(box 1)) := ∑ j with e j = u, B j
  have hF (u : ↥(box 1)) : Slim hp (2*k) d (3*D) (F u) := by
    refine (Slim.sum (by omega) _ (fun j _ => hB j)).mono le_rfl ?_
    rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ((card_le_univ _).trans_eq (Fintype.card_fin 3))) hD
  have hf (u : ↥(box 1)) := (hF u).decays (by omega) hd
  refine ⟨c,fun u => canon hp (F u),hf,?_⟩
  have hsum (u : ↥(box 1)) := Contact.summed_canon hp hk (half_pos hd) (hf u)
  rw [he]
  simp only [hsum]
  simp only [F,map_sum,← sum_sub_distrib]
  refine congrArg (fun v : Hilbert p => c • (Hilbert.tests p).one + v) ?_
  rw [← sum_fiberwise (s := univ) (g := e) (f := fun j => translate hh (Pi.single j 1) (B j) - B j)]
  exact sum_congr rfl fun u _ => sum_congr rfl fun j hj => by rw [← (mem_filter.mp hj).2]

theorem gen_step {ν : ProbabilityMeasure Ω} (hν : IsFreeBoundaryState betaChi ν) :
    ∃ δ₀ > (0:ℝ), ∀ κ : ℝ, 0 < κ → κ ≤ 1 → ∀ k : ℕ, 0 < k → ∀ (m n : ℕ) (B : ℕ → ℝ), (∀ k, 0 ≤ B k) →
      ∃ d > (0:ℝ), ∃ D > (0:ℝ),
      ∀ {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A] {L : ℕ}
        {K : Channel (width m) A} {P : Sensor A 0 L} {O : Sensor A 0 (combine m L)} {p q : Letters A} {δ : ℝ}
        (h : Reported ν p O κ δ) (h' : Reported ν q P κ δ) (hh : Homogeneous p) (hh' : Homogeneous q)
        (hc : Meet.Mixing.Interior K) (hk : K.push q = p), Flight ν p O κ δ n (grouped P m) (rule hc) → δ ≤ δ₀ → 1 ≤ L →
        Tame ν.toMeasure B (fun σ => reading L σ - ∫ τ, reading L τ ∂ν.toMeasure) →
        Tame ν.toMeasure B (fun σ => reading (combine m L) σ - ∫ τ, reading (combine m L) τ ∂ν.toMeasure) →
        ∃ Z : Hilbert p, Decays p (2*k) d D (canon h.entries_pos Z) ∧
          Couple.Shifts hh (2*k) d D
            (summed p (layers h) - (advance hh' h'.entries_pos hk (summed q (layers h')) + Z)) := by
  obtain ⟨δ₁,hδ₁,ha⟩ := ascent hν
  obtain ⟨δ₂,hδ₂,hp⟩ := gen_potential hν
  refine ⟨min δ₁ δ₂,lt_min hδ₁ hδ₂,fun κ hκ hκ' k hk m n B hB => ?_⟩
  obtain ⟨d,hd,D,hD,ha⟩ := ha κ hκ hκ' k hk m n B hB
  obtain ⟨d',hd',D',_,hp⟩ := hp κ hκ hκ' B k hk
  have hc : 0 < 1-exp (-(d/2)) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith only [hd]))
  refine ⟨d/2,half_pos hd,3*D*exp d*(1-exp (-(d/2)))⁻¹,by positivity,?_⟩
  intro A _ _ _ _ L K P O p q δ h h' hh hh' hK hs f hδ hL hT hT'
  obtain ⟨e₁,e₂⟩ := le_min_iff.mp hδ
  have hL' : 1 ≤ combine m L := hL.trans (Nat.le_add_left _ _)
  obtain ⟨hU,h₁,_⟩ := hp h e₂ hL' hT'
  obtain ⟨hV,h₂,_⟩ := hp h' e₂ hL hT
  obtain ⟨Z,W,hZ,hW,he⟩ := ha h h' hh hh' hK hs f e₁ hL hT hU hV
  refine ⟨Z,(hZ.mono le_rfl (by linarith only [hD] : D ≤ 3*D)).decays (by omega) hd,?_⟩
  have h₃ : summed p (layers h) = truth h (gen (combine m L)) := Contact.summed_canon h.entries_pos hk hd' h₁
  have h₄ : summed q (layers h') = truth h' (gen L) := Contact.summed_canon h'.entries_pos hk hd' h₂
  have hb : blockSum hh' m (truth h' (gen L)) = ∑ u ∈ box m, translate hh' u (truth h' (gen L)) := by
    rw [blockSum_apply,← sum_attach (box m)]
    rfl
  rw [h₃,h₄,advance_apply,hb,← sub_sub,he,add_sub_cancel_left]
  exact hW.shifts hk hd

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Tier
end
