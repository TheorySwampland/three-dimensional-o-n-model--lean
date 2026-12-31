module

public import ONModel3D.StatisticalMechanics.Cylinder.Displacement.Transport
public import ONModel3D.StatisticalMechanics.Cylinder.Cuts.Result

/-! Propagate two bounds with a common cut. The cut selection requires
a global bound on a monotone function. Clipping the prediction variance
preserves its increments on the entire lower interval of the chosen cut. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Displacement

open Filter High Stiffness Stiffness.Mark
open LeeYang (mean)
open scoped InnerProductSpace

variable {N L b d : ℕ+}
variable {J : Torus L b d → Torus L b d → ℝ} {H : Torus L b d → SpinSpace N} {E : Axes N}
    {A B S U : Finset (Torus L b d)} {i j : Torus L b d} {r t u C D X P M : ℝ}
variable {a h v Y l : ℝ}
open Stiffness.Predict (given continuous_given given_dependsOn)
open Cylinder.Cuts (bill)

/-- Confinement is only required of the first source, also for a long torus. -/
def Confined (l : ℝ) (A : Finset (Torus L b d)) : Prop :=
  ∃ i, A ⊆ disk (l/8) i

def SectionAt (L b d : ℕ+) (l t r : ℝ) : Prop :=
  ∀ A B : Finset (Torus L b d), Confined l A → apart t A B →
    ∀ W : Finset (Torus L b d) → ℝ, Monotone W →
    ∀ X : ℝ, 0 ≤ X → (∀ S, 0 ≤ W S ∧ W S ≤ X) →
    ∃ S : Finset (Torus L b d), apart (t/8) A S ∧ apart (t/8) B Sᶜ ∧
      bill W r S ≤ r^20 * Real.sqrt (l * X)

theorem SectionAt.clipped (h : SectionAt L b d l t r) (hl : Confined l A) (hAB : apart t A B)
    {W : Finset (Torus L b d) → ℝ} (hW : Monotone W) (h₀ : ∀ S, 0 ≤ W S)
    (hx : 0 ≤ X) (hw : ∀ S, apart (t/8) A S → W S ≤ X) :
    ∃ S : Finset (Torus L b d), apart (t/8) A S ∧ apart (t/8) B Sᶜ ∧
      bill W r S ≤ r^20 * Real.sqrt (l * X) := by
  let W' (U) := min (W U) X
  obtain ⟨S,hS,hT,hs⟩ := h A B hl hAB W' (fun _ _ hg => min_le_min (hW hg) le_rfl) X hx
    (fun U => ⟨le_min (h₀ U) hx,min_le_right _ _⟩)
  have he (U) (hu : U ⊆ S) : W' U = W U := min_eq_left ((hW hu).trans (hw S hS))
  refine ⟨S,hS,hT,le_trans (le_of_eq ?_) hs⟩
  unfold bill
  exact Finset.sum_congr rfl fun i _ => by rw [he S (Finset.Subset.refl _),he _ Finset.sdiff_subset]

def mark (h : ℝ) (A : Finset (Torus L b d)) (i : Torus L b d) : ℝ :=
  if i ∈ A then h / Real.sqrt 2 else 0

abbrev beam (E : Axes N) (h : ℝ) (A : Finset (Torus L b d)) := source E (mark h A)

def Envelope (J : Torus L b d → Torus L b d → ℝ) (H : Torus L b d → SpinSpace N)
    (E : Axes N) (h l v X : ℝ) : Prop :=
  ∀ A B : Finset (Torus L b d), Confined l A → apart v A B →
    variance J H (beam E h A) B ≤ X ∧
    mean (spinAction J H) (fun σ => beam E h A σ * beam E h B σ) ≤ X

theorem initial (hs : ∀ i j, J i j = J j i)
    (hp : ∀ A, Probe H E (mark h A) A M) (hx : M^2 ≤ X) (v : ℝ) :
    Envelope J H E h l v X := by
  intro A B _ _
  refine ⟨(variance_bound hs H B (continuous_source _ _) (hp A).bound).trans hx,?_⟩
  refine LayerBridge.Capacity.mean_le continuous_spinAction
    ((continuous_source _ _).fun_mul (continuous_source _ _)) fun σ => ?_
  refine (le_abs_self _).trans ((le_trans ?_ hx))
  rw [abs_mul,pow_two]
  exact mul_le_mul ((hp A).bound σ) ((hp B).bound σ) (abs_nonneg _)
    ((abs_nonneg _).trans ((hp A).bound σ))

def update (l r D M P C X : ℝ) : ℝ :=
  M * toll D M P + (2*D * Real.sqrt C) * (r^20 * Real.sqrt (l*X)) + M*M*P

theorem Input.advance (w : Input J H E r D M P) (hp : ∀ A, Probe H E (mark h A) A M)
    (hcard : (Fintype.card (Torus L b d) : ℝ) ≤ M) (hP : 0 ≤ P)
    (cut : SectionAt L b d l t r) (hr : 1 ≤ r) (hv : v ≤ t/8)
    (hu : 0 < u) (ht : u+r+2 ≤ t/8) (hX : 0 ≤ X)
    (prev : Envelope J H E h l v X) (hC : 0 ≤ C)
    (hc : ∀ B j, (∀ k ∈ B, u ≤ gap j k) →
      mean (spinAction J H) (endpoint J H E.p (mark h B) j) ≤ C)
    (hy : update l r D M P C X ≤ Y) : Envelope J H E h l t Y := by
  intro A B hl hAB
  have hf := continuous_source E (mark h A)
  obtain ⟨S,hS,hT,hb'⟩ := cut.clipped hl hAB (variance_mono J H hf)
    (variance_nonneg J H hf) hX (fun U he => (prev A U hl (he.weaken hv)).1)
  have hT' := hT.subset (by linarith only [hu,ht,hr])
  have hm : 0 ≤ M := w.size
  have hd' : 0 < D := w.control.positive
  have hstep (U) (hs : Side (t/8) U S) :
      mean (spinAction J H) (fun σ => given J H S (beam E h A) σ * beam E h U σ) ≤ Y := by
    refine (w.pair (hp U) hf (hp A).bound hr (hp A).depends hS hs hu ht hC (hc U)).trans
      (le_trans ?_ hy)
    exact add_le_add (add_le_add (mul_le_mul_of_nonneg_right hcard
      (by unfold toll; positivity)) (mul_le_mul_of_nonneg_left hb' (by positivity))) le_rfl
  constructor
  · refine (variance_mono J H hf hT').trans ?_
    rw [variance,Predict.overlap_eq hf hf]
    exact hstep A (.inl hS)
  · have hv' := hstep B (.inr hT)
    have he := Predict.mean_given_mul (J := J) (h := H) (continuous_source E (mark h B))
      ((hp B).depends.mono (Finset.coe_subset.mpr hT')) hf
    exact he.symm.trans_le hv'

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Displacement
end
