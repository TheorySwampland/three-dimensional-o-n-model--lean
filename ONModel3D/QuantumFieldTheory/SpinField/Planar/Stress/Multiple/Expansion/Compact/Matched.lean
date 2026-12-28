module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Compact.Coordinate

/-! Local agreement of every lattice difference with the corresponding
partial derivative at a separated magnetic word. Agreement is stable
under finite linear combinations with convergent coefficients. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Expansion.Compact

open Critical QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open Filter
open scoped Topology ContDiff

open Fixed Fixed.Construction
open Fixed.Gap.Compact (analytic_derivatives derivatives_sum)

variable {m n : ℕ} {a : ℕ → Spacing} {x : Config 2 n}
    {H : Config 2 m → ℝ} {F : ℕ → (Fin m → Site) → ℝ}

/-- A fixed continuum configuration and any lattice representatives. -/
structure Matched (a : ℕ → Spacing) (F : ℕ → (Fin m → Site) → ℝ)
    (H : Config 2 m → ℝ) (y : Config 2 m) : Prop where
  analytic : AnalyticAt ℝ H y
  limit : ∀ I : List (Fin m × Fin 3), ∀ u : ℕ → Fin m → Site,
    Tendsto (fun j => position (a j) ∘ u j) atTop (𝓝 y) →
    Tendsto (fun j => differences (a j) I (F j) (u j)) atTop (𝓝 (derivatives I H y))

theorem Matched.sum {ι : Type} [Fintype ι] {y : Config 2 m}
    {V : ι → ℕ → (Fin m → Site) → ℝ} {W : ι → Config 2 m → ℝ}
    {c : ℕ → ι → ℝ} {d : ι → ℝ} (hs : ∀ i, Matched a (V i) (W i) y)
    (hc : ∀ i, Tendsto (fun j => c j i) atTop (𝓝 (d i))) :
    Matched a (fun j u => ∑ i, c j i * V i j u) (fun v => ∑ i, d i * W i v) y := by
  have hd (i) := (hs i).analytic
  refine ⟨?_, fun I u hu => ?_⟩
  · exact Finset.analyticAt_fun_sum _ fun i _ => analyticAt_const.mul (hd i)
  · simp only [differences_expansion, derivatives_sum d W hd]
    exact tendsto_finsetSum _ fun i _ => (hc i).mul ((hs i).limit I u hu)

def single {R : Type} [Zero R] [One R] (p : Fin m × Fin 3) : Fin m → Fin 3 → R :=
  Pi.single p.1 (Pi.single p.2 1)

theorem differences_add (b : Spacing) (I : List (Fin m × Fin 3))
    (f g : (Fin m → Site) → ℝ) (u : Fin m → Site) :
    differences b I (fun v => f v + g v) u =
      differences b I f u + differences b I g u := by
  induction I generalizing u with
  | nil => rfl
  | cons p I ih =>
    have step (h : (Fin m → Site) → ℝ) :
        differences b (p::I) h u =
          (differences b I h (u + single p) - differences b I h u) / b.val := rfl
    rw [step, step, step, ih, ih, add_sub_add_comm, add_div]

theorem derivatives_add {f g : Config 2 m → ℝ} {y : Config 2 m}
    (hf : AnalyticAt ℝ f y) (hg : AnalyticAt ℝ g y) (I : List (Fin m × Fin 3)) :
    derivatives I (fun v => f v + g v) y = derivatives I f y + derivatives I g y := by
  induction I generalizing y with
  | nil => rfl
  | cons p I ih =>
    have he : derivatives I (fun v => f v + g v) =ᶠ[𝓝 y]
        fun v => derivatives I f v + derivatives I g v :=
      (hf.eventually_analyticAt.and hg.eventually_analyticAt).mono fun _ h => ih h.1 h.2
    change fderiv ℝ (derivatives I (fun v => f v + g v)) y (single p) = _
    rw [he.fderiv_eq, fderiv_fun_add (analytic_derivatives hf I).differentiableAt
      (analytic_derivatives hg I).differentiableAt]
    rfl

theorem derivatives_congr {f g : Config 2 m → ℝ} {y : Config 2 m}
    (h : f =ᶠ[𝓝 y] g) (I : List (Fin m × Fin 3)) :
    derivatives I f y = derivatives I g y := by
  induction I generalizing y with
  | nil => exact h.eq_of_nhds
  | cons p I ih =>
    have he : derivatives I f =ᶠ[𝓝 y] derivatives I g :=
      h.eventuallyEq_nhds.mono fun _ hz => ih hz
    exact congrArg (fun T : Config 2 m →L[ℝ] ℝ => T (single p)) he.fderiv_eq

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Expansion.Compact
end
