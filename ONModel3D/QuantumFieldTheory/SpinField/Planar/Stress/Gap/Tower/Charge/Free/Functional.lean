module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tower.Charge.Free.Transport

/-! # Ward functionals in a word with two fixed points -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Tower.Charge.Chart

open Critical NonGaussian Scaling Filter MeasureTheory QFTInfra.Foundation
open Critical.Interaction hiding radius
open QFTInfra.CFT QFTInfra.Field.CorrelationFunction
open Construction Construction.ContactGrid
open Construction.Response (mesh mesh_val mesh_vanishing)
open scoped Topology ContDiff

open Tier (Space basis turn basis_unit basis_inner)
open Tier.Ward (Velocity quadratic)
open Gap.Free.Motion (fromChart weights pull original translated response)
open Gap.Free (moved)
open scoped InnerProductSpace

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {z : Spacing → Spacing}
    {n : ℕ → ℕ} {E : Type} [AddCommGroup E] [Module ℝ E] {P : System ν z n E}
    {Δ B : ℝ} {m : ℕ} {a : Fin m → Space} {V : Point 2 → Point 2}

local notation "p₀" => basis 2
open WardFlux.Single (localAction)
open Gap.Free.Reading (place labels correl injective_motion)

def value (F : Realization P Δ B) (l : Fin m → Fin 2) (x y : P.carrier)
    (a : Fin m → Space) : ℝ :=
  pull p₀ Δ (correl F.kernel (fun u : P.carrier => F.point u.val) F.spin l x y) a

theorem ActsAtPair.total {L R : Module.End ℝ P.carrier}
    (F : Realization P Δ B) (h : ActsAtPair F.action V L R)
    (l : Fin m → F.Label) {y : Config 2 m} (hy : Function.Injective y)
    {g : Fin m → Point 2 → ℝ} (hg : ∀ i, Isolates y i (g i)) :
    (∑ i, charge F.kernel F.stress l y V (g i)) = 0 := by
  choose f hf using fun i => linear F.joint F.stress l hy
    (hg i).smooth (hg i).compact (hg i).flat 0
  have he (W : Point 2 → Point 2) (hW : ContDiff ℝ ∞ W) :
      (∑ i, f i) W = ∑ i, charge F.kernel F.stress l y W (g i) := by
    simp only [LinearMap.sum_apply,fun i => hf i W hW,sub_zero]
  rw [← he V h.smooth]
  exact h.first _ 0 0 fun v => (he _ v.smooth).trans (Total.sum F.total F.joint l hy v hg)

theorem linear_first (F : Realization P Δ B) (l : Fin m → F.Label)
    {y : Config 2 (m+1)} (hy : Function.Injective y) :
    ∃ g : P.carrier →ₗ[ℝ] ℝ, ∀ x, g x = F.kernel (m+1) (Fin.cons (F.point x.val) l) y := by
  have h := origin_linear (P := P.quotient) F.joint F.readings.growing
    (ρ := fun x : P.carrier => F.point x.val) (fun x => F.point_eq _) l hy
  exact ⟨h.mk' _,fun _ => rfl⟩

theorem linear_right (F : Realization P Δ B) (j : F.Label) (l : Fin m → F.Label)
    {y : Config 2 (m+2)} (hy : Function.Injective y) :
    ∃ g : P.carrier →ₗ[ℝ] ℝ, ∀ x,
      g x = F.kernel (m+2) (Fin.cons j (Fin.cons (F.point x.val) l)) y := by
  let e := Equiv.swap (0 : Fin (m+2)) 1
  obtain ⟨g,hg⟩ := linear_first F (Fin.cons j l) (hy.comp e.injective)
  refine ⟨g,fun x => ?_⟩
  rw [hg, ← F.joint.permute F.readings.growing _ hy e]
  rw [show e = Equiv.swap 0 1 from rfl,Repeat.swap_cons]

theorem ActsAtPair.left {L R : Module.End ℝ P.carrier}
    (F : Realization P Δ B) (h : ActsAtPair F.action V L R) (l : Fin m → F.Label)
    {y : Config 2 (m+1)} (hy : Function.Injective y) (hy₀ : y 0 = 0)
    (x : P.carrier) {g : Point 2 → ℝ} (hg : Isolates y 0 g) :
    charge F.kernel F.stress (Fin.cons (F.point x.val) l) y V g =
      F.kernel (m+1) (Fin.cons (F.point (L x).val) l) y := by
  obtain ⟨q,hq⟩ := linear_first F l hy
  obtain ⟨f,hf⟩ := linear F.joint F.stress (Fin.cons (F.point x.val) l) hy
    hg.smooth hg.compact hg.flat 0
  simp only [sub_zero] at hf
  rw [← hf V h.smooth,← hq]
  refine h.first f q x fun v => ?_
  have he := F.adjoins.slot F.joint P.free F.readings.growing (Fin.cons (F.point x.val) l)
    hy 0 x (Fin.cons_zero _ _) v hg
  simp only [hy₀,sub_zero,Fin.update_cons_zero] at he
  exact (hf _ v.smooth).trans (he.trans (hq _).symm)

theorem ActsAtPair.right {L R : Module.End ℝ P.carrier}
    (F : Realization P Δ B) (h : ActsAtPair F.action V L R) (j : F.Label)
    (l : Fin m → F.Label) {y : Config 2 (m+2)} (hy : Function.Injective y)
    (hy₁ : y 1 = point p₀) (x : P.carrier) {g : Point 2 → ℝ} (hg : Isolates y 1 g) :
    charge F.kernel F.stress (Fin.cons j (Fin.cons (F.point x.val) l)) y V g =
      F.kernel (m+2) (Fin.cons j (Fin.cons (F.point (R x).val) l)) y := by
  obtain ⟨q,hq⟩ := linear_right F j l hy
  let r := (Fin.cons j (Fin.cons (F.point x.val) l) : Fin (m+2) → F.Label)
  obtain ⟨f,hf⟩ := linear F.joint F.stress r hy hg.smooth hg.compact hg.flat 0
  simp only [sub_zero] at hf
  change charge F.kernel F.stress r y V g = _
  rw [← hf V h.smooth,← hq]
  refine h.second f q x fun v => ?_
  have he := F.adjoins.slot F.joint P.free F.readings.growing r hy 1 x rfl v hg
  have hr (u : F.Label) : Function.update r 1 u = Fin.cons j (Fin.cons u l) := by
    funext a
    cases a using Fin.cases with
    | zero => simp [r]
    | succ a =>
      cases a using Fin.cases with
      | zero => simp [r]
      | succ a =>
        have hne : a.succ.succ ≠ (1 : Fin (m+2)) :=
          fun he => (Fin.succ_ne_zero a) (Fin.succ_injective _ he)
        rw [Function.update_of_ne hne]
        simp only [r,Fin.cons_succ]
  rw [hy₁,hr] at he
  exact (hf _ (v.shifted_smooth (point p₀))).trans (he.trans (hq _).symm)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Tower.Charge.Chart
end
