module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Local.Total.Single
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Local.Level.Scalar
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Local.Column
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Full.Chart


/-! Read the jet integral against every normal exterior test. A fixed unary placement may be applied before the reading. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Local.Total

open Network Network.Flow Finset Module
open UniqueCFT.Rigidity.Arc (Jet)
open Flow.Slot (Mass point)
open QFTInfra.Foundation (Point)
open Critical (Spacing)
open Placement (Layout place stack)
open Report (vacuum)
open Initial.Place (blank)
open scoped Classical

variable {κ : Type} {F : Network.Flow.Frame κ} {q u v s : ℝ} {n k : ℕ}
    (L : Layout F q u k) (η : Wide) (hA : 1 ≤ F.protect) (hq : q < 1/2)


open MeasureTheory

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {f : Ω → Mass F q} {X : Mass F q}

theorem carry (M : Layout F q u 1) (h : Average μ X f) :
    Average μ (M.product η hA hq (fun _ => X)) (fun y => M.product η hA hq (fun _ => f y)) := by
  constructor
  · intro t
    obtain ⟨v,hv⟩ := unary η hA hq M t
    dsimp only at hv
    simp_rw [hv]
    exact h.integrable v
  intro t
  obtain ⟨v,hv⟩ := unary η hA hq M t
  dsimp only at hv
  simp_rw [hv]
  exact h.eval v

variable {η : Wide} {P : Probes n F u} {R : Family → Jet ℂ n}
    (g : Full.Chart η P R) (O : Family)

include g

theorem represents : ∃ t : Values n (Table.Map (Flow.Slot.Local F u)), ∀ x,
    pair (P O) x = read x t := by
  have hf (i : Index n) : Initial.Tested (P O i) := g.normal O i
  choose T hT using hf
  refine ⟨T,fun x => congrArg (fun a => pair a x) ?_⟩
  exact funext fun i => ContinuousLinearMap.ext (hT i)

theorem pairing {W : Values n (Mass F u)} {w : Ω → Values n (Mass F u)}
    (h : ∀ i, Average μ (W i) (fun y => w y i)) (l : Dual ℝ (Jet ℂ n)) :
    Integrable (fun y => l (pair (P O) (w y))) μ ∧
      l (pair (P O) W) = ∫ y, l (pair (P O) (w y)) ∂μ := by
  obtain ⟨t,ht⟩ := represents g O
  simp_rw [ht]
  exact Average.read h t l

theorem region_pair {S : Set (Point 2)} {W : Values n (Mass F u)} {w : S → Values n (Mass F u)}
    (hS : MeasurableSet S) (c : ℝ)
    (h : ∀ i, Average (region S) (W i) (fun y => c • w y i))
    (l : Dual ℝ (Jet ℂ n)) (f : Point 2 → ℝ)
    (he : ∀ y : S, c * l (pair (P O) (w y)) = f y.val) :
    IntegrableOn f S ∧ l (pair (P O) W) = ∫ y in S, f y := by
  have ht := pairing g O (w := fun y => c • w y) h l
  have hr : (fun y => l (pair (P O) (c • w y))) = fun y => f y.val := by
    funext y
    rw [Level.pair_smul,map_smul,smul_eq_mul,he]
  rw [hr] at ht
  rw [integrableOn_iff_comap_subtypeVal hS,← integral_subtype_comap hS]
  exact ht

theorem window_pair {S : Set (Point 2)} {a : Spacing}
    (H : Window F q u k S a) (V : Values n (Mass F q)) (W : Fin k → Values n (Mass F q))
    (l : Dual ℝ (Jet ℂ n)) (f : Point 2 → ℝ)
    (he : ∀ y : S, (a.val^3)⁻¹ * l (pair (P O) (H.atPoint η hA hq V W y)) = f y.val) :
    IntegrableOn f S ∧ l (pair (P O) (H.column η hA hq V W)) = ∫ y in S, f y :=
  region_pair g O H.measurable _ (H.average η hA hq V W) l f he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Local.Total
end
