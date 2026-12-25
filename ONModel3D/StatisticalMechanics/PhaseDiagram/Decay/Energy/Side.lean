module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Energy.Definition
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Infrared.ScalarSource
public import NonzeroQFT.HankelSpectrumMonotone

/-! The reflection form of a lattice kernel on finitely supported sources,
summable/laplacian.md. A side is one coordinate or one face diagonal normal.
The form at depth `n` pairs a source with the mirror image of another one. The
Laplacian of a source is the Laplacian of the kernel. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Energy

open Infrared (step scalarLaplace)
open Radial (lap)

/-- The normal of the first coordinate mirror or of the first diagonal mirror. -/
inductive Side | axis | diagonal

namespace Side

/-- The level of a site above the mirror. -/
def level : Side → Site → ℤ
  | axis, x => x 0
  | diagonal, x => x 0 + x 1

/-- The displacement from the mirror image of `y` to `x`. -/
def meet : Side → Site → Site → Site
  | axis, x, y => ![x 0 + y 0, x 1 - y 1, x 2 - y 2]
  | diagonal, x, y => ![x 0 + y 1, x 1 + y 0, x 2 - y 2]

/-- The lattice normal. -/
def normal : Side → Site
  | axis => ![1,0,0]
  | diagonal => ![1,1,0]

/-- The mirror through the origin with the opposite sign. -/
def turn : Side → Site → Site
  | axis, y => ![y 0, -y 1, -y 2]
  | diagonal, y => ![y 1, y 0, -y 2]

theorem meet_eq (v : Side) (x y : Site) : v.meet x y = x + v.turn y := by
  cases v <;> ext k <;> fin_cases k <;> simp [meet,turn,sub_eq_add_neg]

theorem turn_add (v : Side) (x y : Site) : v.turn (x+y) = v.turn x + v.turn y := by
  cases v <;> ext k <;> fin_cases k <;> simp [turn] <;> ring

theorem turn_turn (v : Side) (x : Site) : v.turn (v.turn x) = x := by
  cases v <;> ext k <;> fin_cases k <;> simp [turn]

theorem turn_normal (v : Side) : v.turn v.normal = v.normal := by
  cases v <;> ext k <;> fin_cases k <;> simp [turn,normal]

theorem turn_step (v : Side) (f : Site → ℝ) :
    (∑ k : Fin 3, (f (v.turn (step k)) + f (v.turn (-step k)))) =
      ∑ k : Fin 3, (f (step k) + f (-step k)) := by
  have h (a b : Site) (h : a = b) : f a = f b := congrArg f h
  cases v
  · simp only [Fin.sum_univ_three]
    rw [h (turn axis (step 0)) (step 0) (by ext k; fin_cases k <;> simp [turn,step]),
      h (turn axis (-step 0)) (-step 0) (by ext k; fin_cases k <;> simp [turn,step]),
      h (turn axis (step 1)) (-step 1) (by ext k; fin_cases k <;> simp [turn,step]),
      h (turn axis (-step 1)) (step 1) (by ext k; fin_cases k <;> simp [turn,step]),
      h (turn axis (step 2)) (-step 2) (by ext k; fin_cases k <;> simp [turn,step]),
      h (turn axis (-step 2)) (step 2) (by ext k; fin_cases k <;> simp [turn,step])]
    ring
  · simp only [Fin.sum_univ_three]
    rw [h (turn diagonal (step 0)) (step 1) (by ext k; fin_cases k <;> simp [turn,step]),
      h (turn diagonal (-step 0)) (-step 1) (by ext k; fin_cases k <;> simp [turn,step]),
      h (turn diagonal (step 1)) (step 0) (by ext k; fin_cases k <;> simp [turn,step]),
      h (turn diagonal (-step 1)) (-step 0) (by ext k; fin_cases k <;> simp [turn,step]),
      h (turn diagonal (step 2)) (-step 2) (by ext k; fin_cases k <;> simp [turn,step]),
      h (turn diagonal (-step 2)) (step 2) (by ext k; fin_cases k <;> simp [turn,step])]
    ring

end Side

theorem lap_eq (K : Site → ℝ) (x : Site) :
    lap K x = 6 * K x - ∑ k : Fin 3, (K (x + step k) + K (x + -step k)) := by
  simp only [lap,Fin.sum_univ_three,sub_eq_add_neg]
  ring

/-- The Laplacian of the kernel in the reflected variable. -/
theorem lap_turn (v : Side) (K : Site → ℝ) (z y : Site) :
    lap (fun u => K (z + v.turn u)) y = lap K (z + v.turn y) := by
  rw [lap_eq,lap_eq]
  simp only [v.turn_add,← add_assoc]
  exact congrArg _ (v.turn_step fun u => K (z + v.turn y + u))

/-- The reflection form at depth `n`. -/
def form (K : Site → ℝ) (v : Side) (n : ℕ) : (Site →₀ ℝ) →ₗ[ℝ] (Site →₀ ℝ) →ₗ[ℝ] ℝ :=
  Finsupp.linearCombination ℝ fun x => Finsupp.linearCombination ℝ fun y =>
    K (v.meet x y + n • v.normal)

variable {K : Site → ℝ} {v : Side} {n : ℕ}

theorem form_apply (f g : Site →₀ ℝ) :
    form K v n f g = f.sum fun x a => g.sum fun y b => a * (b * K (v.meet x y + n • v.normal)) := by
  simp only [form,Finsupp.linearCombination_apply,Finsupp.sum,LinearMap.sum_apply,
    LinearMap.smul_apply,smul_eq_mul,Finset.mul_sum]

theorem form_single (x y : Site) (a b : ℝ) :
    form K v n (.single x a) (.single y b) = a * (b * K (v.meet x y + n • v.normal)) := by
  rw [form_apply,Finsupp.sum_single_index (by simp),Finsupp.sum_single_index (by simp)]

theorem scalarLaplace_add (f g : Site →₀ ℝ) :
    scalarLaplace (f+g) = scalarLaplace f + scalarLaplace g := by
  ext x
  simp only [Infrared.scalarLaplace_apply,Finsupp.add_apply,Fin.sum_univ_three]
  ring

theorem scalarLaplace_single (y : Site) (b : ℝ) :
    scalarLaplace (.single y b) = .single y (6*b) -
      ∑ k : Fin 3, ((.single (y + step k) b : Site →₀ ℝ) + .single (y + -step k) b) := by
  classical
  ext x
  have h1 (k : Fin 3) : (y = x + step k) = (y + -step k = x) :=
    propext (by rw [← sub_eq_add_neg,sub_eq_iff_eq_add])
  have h2 (k : Fin 3) : (y = x - step k) = (y + step k = x) :=
    propext eq_sub_iff_add_eq
  simp only [Infrared.scalarLaplace_apply,Fin.sum_univ_three,Finsupp.sub_apply,Finsupp.add_apply,
    Finsupp.single_apply,h1,h2]
  by_cases h : y = x <;> simp only [h,ite_true,ite_false] <;> ring

theorem sum_scalarLaplace (g : Site →₀ ℝ) (u : Site → ℝ) :
    ((scalarLaplace g).sum fun y b => b * u y) = g.sum fun y b => b * lap u y := by
  have hl (F : Site →₀ ℝ) (w : Site → ℝ) :
      (F.sum fun y b => b * w y) = Finsupp.linearCombination ℝ w F := by
    simp only [Finsupp.linearCombination_apply,smul_eq_mul]
  simp only [hl]
  induction g using Finsupp.induction_linear with
  | zero =>
    have h : scalarLaplace (0 : Site →₀ ℝ) = 0 := by
      ext x
      simp [Infrared.scalarLaplace_apply]
    rw [h,map_zero,map_zero]
  | add f g hf hg => rw [scalarLaplace_add,map_add,map_add,hf,hg]
  | single y b =>
    simp only [scalarLaplace_single,map_sub,map_add,Finsupp.linearCombination_single,
      smul_eq_mul,lap_eq,Fin.sum_univ_three]
    ring

theorem form_laplace_right (f g : Site →₀ ℝ) :
    form K v n f (scalarLaplace g) = form (lap K) v n f g := by
  rw [form_apply,form_apply]
  refine Finsupp.sum_congr fun x _ => ?_
  simp only [← Finsupp.mul_sum]
  congr 1
  rw [sum_scalarLaplace]
  refine Finsupp.sum_congr fun y _ => ?_
  congr 1
  have h := lap_turn v K (x + n • v.normal) y
  simp only [v.meet_eq]
  rw [show x + v.turn y + n • v.normal = x + n • v.normal + v.turn y by abel,← h]
  congr 1
  funext u
  congr 1
  abel

theorem form_laplace_left (f g : Site →₀ ℝ) :
    form K v n (scalarLaplace f) g = form (lap K) v n f g := by
  have hs (F : Site →₀ ℝ) (J : Site → ℝ) : form J v n F g =
      F.sum fun x a => a * g.sum fun y b => b * J (v.meet x y + n • v.normal) := by
    rw [form_apply]
    simp only [Finsupp.mul_sum]
  rw [hs,hs,sum_scalarLaplace]
  refine Finsupp.sum_congr fun x _ => ?_
  congr 1
  simp only [lap_eq,v.meet_eq,Finsupp.sum,mul_sub,Finset.sum_sub_distrib,Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun y _ => ?_
    ring
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [show x + v.turn y + n • v.normal + step k = x + step k + v.turn y + n • v.normal by abel,
    show x + v.turn y + n • v.normal + -step k = x + -step k + v.turn y + n • v.normal by abel]
  ring

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Energy
end
