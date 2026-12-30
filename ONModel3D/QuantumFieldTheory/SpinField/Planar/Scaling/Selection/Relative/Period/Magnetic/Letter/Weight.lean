module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Observation
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Table.Analytic
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Canonical.Derivative
import Mathlib.Tactic.Positivity

/-! The observation bound for scalar functions with a common analytic
radius and possibly different constants. A single positive weight per
label pays for every directional word. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic

open Chart Set Filter Module
open Network.Flow (Response)
open scoped Topology

variable {Ω G E : Type} [MeasurableSpace Ω] [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {c : Ω → ℝ} {hc : ∀ ω, 0 ≤ c ω} {hm : Measurable c}
    {o : ℝ → Network.Table.Map Ω} {ρ K β : ℝ}
    (R : Response G c hc hm o 0 1 ρ K)
    {P : Network.Table.Map Ω → G →L[ℝ] E} {J : G ≃L[ℝ] E}
    {N : Network.Table.Map Ω → G →L[ℝ] G}

open Strip Selection.Scale

variable {ι Λ : Type} (b : Basis ι ℝ E) {L : ℝ}
    {g : Λ → Network.Table.Map Ω → ℝ} {B u : Λ → ℝ}

def rowValue (β : ℝ) (J : G ≃L[ℝ] E) (P : Network.Table.Map Ω → G →L[ℝ] E)
    (g : Λ → Network.Table.Map Ω → ℝ) (t : Λ) : List ι → ℂ :=
  Canonical.derivatives (T := fun _ => Network.Table.Map Ω) (fun a => o (a*β)) J
    (coordinate c hc hm β P) (field R β) b (fun x => (g t x : ℂ))

private theorem weighted_tensor {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {f : X → ℝ} {x : X} {y a : ℝ} (hL : 0 ≤ L) (hy : 0 ≤ y) (ha : a*y ≤ 1)
    (hf : Geometric f x L a) (t : List X) :
    ‖(y:ℂ) * tensor (fun x => (f x : ℂ)) x t‖ ≤ Selection.Scale.weight L t := by
  have he : tensor (fun x => (f x : ℂ)) x t = Complex.ofReal (tensor f x t) :=
    tensor_target hf.analytic Complex.ofRealCLM t
  have hw : 0 ≤ Selection.Scale.weight L t := by rw [weight_eq]; positivity
  rw [he,norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_of_nonneg hy]
  refine (mul_le_mul_of_nonneg_left (hf.tensor_bound t) hy).trans ?_
  rw [← mul_assoc,mul_comm y a]
  exact mul_le_of_le_one_left hw ha

private theorem weighted_expand {X : Type} (v : FieldWord ι X) (f : List X → ℂ) (a : ℂ)
    (n : ℕ) (w : Fin n → ι) :
    a * expand v n w f = expand v n w (fun t => a * f t) := by
  let A : ℂ →+ ℂ := { toFun := (a * ·), map_zero' := mul_zero _, map_add' := fun _ _ => mul_add _ _ _ }
  exact Strip.commute v v id A n w f _ (fun _ _ _ _ => rfl) (fun t => by rw [List.map_id]; rfl)

variable [Fintype ι] [CompleteSpace G]

theorem weighted_bound (hβ : 0 < β) (hb : β ≤ 1)
    (hp : AnalyticAt ℝ P (o β)) (hj : P (o β) = J.toContinuousLinearMap)
    (hL : 0 ≤ L) (hB : ∀ t, 0 ≤ B t) (hg : ∀ t, Geometric (g t) (o β) L (B t))
    (hu : ∀ t, 0 < u t) (hc' : ∀ t, u t * B t ≤ 1) :
    ∃ D > (0:ℝ), ∀ t, Shift.Estimate D (fun w => (u t : ℂ) * rowValue R b β J P g t w) := by
  obtain ⟨r,hr,k,hp',hy,_⟩ := strip_bounds R hβ hb hp hj
    (N := fun _ => 0) analyticAt_const
  let A := coordinate c hc hm β P
  let Y := field R β
  let x := fun t => o (t*β)
  obtain ⟨D,M,hD,hM,hY⟩ := Strip.control (T := fun _ => Network.Table.Map Ω)
    x J A Y hr hp' hy
  let H := max D L
  have hH : 0 < H := hD.trans_le (le_max_left _ _)
  have hx (a t : ℝ) (ha : 0 < a) (hat : a < t) (ht : t ≤ 1) :
      Geometric (Chart.response J A Y t a) (x a) H (M/(t-a)) :=
    (hY a t ha hat ht).increase hD.le (div_pos hM (sub_pos.mpr hat)).le (le_max_left _ _) le_rfl
  obtain ⟨C,hC,hv⟩ := directions_bound (T := fun _ => Network.Table.Map Ω) hM b hx
  have hw := (restricts (P := P) R hβ hb).compatible J b fun a t ha hat ht => (hY a t ha hat ht).analytic
  let W := directions (T := fun _ => Network.Table.Map Ω) x (Chart.response J A Y) b
  let q := fun l : List (Network.Table.Map Ω) => (Selection.Scale.weight H l : ℂ)
  have hq (l) : ‖q l‖ ≤ 1 * Selection.Scale.weight H l := by
    have hn : 0 ≤ Selection.Scale.weight H l := by rw [weight_eq]; positivity
    simp only [q,Complex.norm_real,Real.norm_of_nonneg hn,one_mul,le_refl]
  obtain ⟨D₀,h₀,hs⟩ := Canonical.size W q hH hC one_pos hv hw hq
  refine ⟨D₀,h₀,fun t w => ?_⟩
  change ‖(u t:ℂ) * expand (state W 1) w.length w.get
    (tensor (fun z => (g t z : ℂ)) (x 1))‖ ≤ D₀^(w.length+1) * w.length.factorial
  rw [weighted_expand]
  refine (Network.Table.expand_le _ _ _ _ q ?_).trans ((Complex.re_le_norm _).trans (hs w))
  intro l
  have h : Geometric (g t) (x 1) H (B t) := by
    rw [show x 1 = o β by simp [x]]
    exact (hg t).increase hL (hB t) (le_max_right _ _) le_rfl
  exact weighted_tensor hH.le (hu t).le ((mul_comm _ _).trans_le (hc' t)) h l

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic
end
