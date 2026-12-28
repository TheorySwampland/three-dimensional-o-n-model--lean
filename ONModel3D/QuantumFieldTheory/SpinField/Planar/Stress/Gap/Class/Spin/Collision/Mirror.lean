module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Class.Spin.Collision.Shift
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Class.Spin.Collision.Weak
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tower.Charge.Word

/-! # Replacing the spectator by its exact lattice reflection -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Class.Spin

open Critical NonGaussian Scaling Filter MeasureTheory QFTInfra.Foundation
open Critical.Interaction hiding radius
open QFTInfra.CFT QFTInfra.Field.CorrelationFunction Construction
open Multiple.Expansion.Window.Table (ringRegion ring_compact ringRegion_neg)
open Grading (Action)
open Tier.Ward (Velocity)
open Stress.Collision
open Tower.Charge (Isolates Adjoins charge Empty)
open WardFlux.Single (Killing)
open scoped Topology ContDiff

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {z : Spacing → Spacing}
    {n : ℕ → ℕ} {ι E : Type} {Y : ι → PointSource n} {H : PointSource.Collection ι}
    {τ κ : Fin 3 × Fin 3 → ι} {b : ι} {ρ : E → ι} {F : Fin 3 → Fin 3 → E}
    {r t : ℝ} {g : RealTest} {u : Point 2}

variable [AddCommGroup E] [Module ℝ E] {P : Tower.System ν z n E}
    {S : Tower.Symmetry P} {c : Part}

theorem reflected_point (S : Tower.Symmetry P) (hρ : ∀ x, (Y (ρ x)).X = (P.source x).X)
    (x : P.carrier) :
    (Y (ρ (S.act (Tower.Motion.coord 2) x))).X =
      (Tower.reflected (P.quotient.source x)).X := by
  rw [hρ,S.value]
  funext i σ
  rw [Tower.Motion.act_apply,Tower.Motion.coord_index]
  rfl

private theorem triple_injective {p : Point 2} (hp : p ≠ 0) (he : p ≠ axis 2) :
    Function.Injective (![p,0,axis 2] : Config 2 3) := by
  change Function.Injective (Fin.cons p (![0,axis 2] : Config 2 2))
  refine Fin.cons_injective_iff.mpr ⟨?_,standard_injective⟩
  rintro ⟨i,h⟩
  fin_cases i
  · exact hp h.symm
  · exact he h.symm

theorem ShiftLimit.reflect (R : Tower.Readings P) (hj : PointSource.Joint ν Y H)
    (hd : ∀ a, ∃ p : ℝ, (Y a).Degree p) (hρ : ∀ x, (Y (ρ x)).X = (P.source x).X)
    {x : P.carrier} (hx : Tier.Aligned S.J c x)
    (h : ShiftLimit H τ b (ρ x)) :
    ShiftLimit H τ b (ρ (S.act (Tower.Motion.coord 2) x)) := by
  let y := S.act (Tower.Motion.coord 2) x
  have hp : P.project y = x := by
    have h₃ := hx.third
    rw [Tower.Symmetry.J, Tower.planeMotion_basis] at h₃
    exact h₃
  have he (a : ι) {p : Config 2 3} (hw : Function.Injective p) :
      H 3 ![a,b,ρ y] p = H 3 ![a,b,ρ x] p := by
    have hu (k : ι) : Function.update ![a,b,ρ y] 2 k = ![a,b,k] := by
      funext l
      fin_cases l <;> simp
    have ht := Tower.Charge.word_project R hj hd hρ ![a,b,ρ y] 2 hw y
    rwa [hu,hp,hu] at ht
  intro i j r u v hr hu hv
  have hl : Tendsto (fun n => r n • u n) atTop (𝓝 0) := by
    simpa only [zero_smul] using ((tendsto_nhdsWithin_iff.mp hr).1.smul hu)
  have hl' := hl.neg
  rw [neg_zero] at hl'
  have ha := eventually_ne_nhds (WardFlux.Chart.axis_ne 2).symm
  refine (h i j r u v hr hu hv).congr' ?_
  filter_upwards [hr.eventually self_mem_nhdsWithin,hu.eventually (eventually_ne_nhds hv),
    hl.eventually ha,hl'.eventually ha] with m hm hm' h₁ h₂
  have hne := smul_ne_zero (show 0 < r m from hm).ne' hm'
  have hi := triple_injective hne h₁
  have hi' := (triple_injective (neg_ne_zero.mpr hne) h₂).comp (Equiv.swap 0 1).injective
  rw [Matrix.cons_cons_comp_swap_zero_one] at hi'
  change _ = _ * (H 3 ![τ (i,j),b,ρ y] _ - H 3 ![τ (i,j),b,ρ y] _)
  rw [he _ hi,he _ hi']

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Class.Spin
end
