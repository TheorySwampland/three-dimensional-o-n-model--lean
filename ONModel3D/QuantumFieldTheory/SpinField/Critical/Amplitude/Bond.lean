module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Amplitude.Response
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Replacement.Free

/-! One sign per site in the finite region. The profile gives
the spin length in the region and the signed coordinate outside it.
Setting it to zero outside deletes just the crossing interactions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Amplitude

open MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open ConstructiveQFT.Model.Ising3D.ScalingLimit.FiniteSpin
open AxialComparison
open scoped unitInterval

open Sign (Assignment)
open Replacement (signAt)

variable {D Λ : Finset Site} {β : ℝ}

def value (z : Site → ℝ) (b : Assignment D) (x : Site) : ℝ := z x * signAt b x

def energy (edges : Finset (Site × Fin 3)) (f : Site → ℝ) : ℝ :=
  ∑ e ∈ edges, f e.1 * f (target e)

def w (β : ℝ) (z : Site → ℝ) (b : Assignment D) : ℝ :=
  Real.exp (β * energy (incidentBonds D) (value z b))

def mass (β : ℝ) (D : Finset Site) (z : Site → ℝ) : ℝ :=
  ∑ b : Assignment D, w β z b

theorem w_pos (β : ℝ) (z : Site → ℝ) (b : Assignment D) : 0 < w β z b :=
  Real.exp_pos _

theorem mass_pos (β : ℝ) (D : Finset Site) (z : Site → ℝ) : 0 < mass β D z :=
  Finset.sum_pos (fun _ _ => w_pos _ _ _) Finset.univ_nonempty

theorem continuous_energy (edges : Finset (Site × Fin 3)) : Continuous (energy edges) :=
  continuous_finsetSum edges fun e _ => (continuous_apply e.1).mul (continuous_apply (target e))

theorem continuous_w (β : ℝ) (b : Assignment D) :
    Continuous fun z => w β z b := by
  have hv : Continuous fun z : Site → ℝ => value z b :=
    continuous_pi fun x =>
      (continuous_apply x : Continuous fun z : Site → ℝ => z x).mul_const (signAt b x)
  exact (((continuous_energy (incidentBonds D)).comp hv).const_mul β).rexp

theorem continuous_mass (β : ℝ) (D : Finset Site) : Continuous (mass β D) :=
  continuous_finsetSum _ fun b _ => continuous_w β b

def vertex (D : Finset Site) (x : Site) : ↥D → ℕ :=
  if hx : x ∈ D then Pi.single ⟨x,hx⟩ 1 else 0

def powers (D : Finset Site) (e : ↥(incidentBonds D)) : ↥D → ℕ :=
  vertex D e.val.1 + vertex D (target e.val)

def coupling (β : ℝ) (D : Finset Site) (z : Site → ℝ) (e : ↥(incidentBonds D)) : ℝ :=
  β * (z e.val.1 * z (target e.val))

theorem vertex_eval (x : Site) (b : Assignment D) :
    monomial (vertex D x) b = signAt b x := by
  by_cases hx : x ∈ D
  · rw [vertex,dite_eq_left hx,sign_single,signAt,dite_eq_left hx]
  · simp [vertex,hx,monomial,signAt]

theorem w_eq (β : ℝ) (z : Site → ℝ) (b : Assignment D) :
    w β z b = boltzmann Finset.univ (powers D) (coupling β D z) b := by
  rw [w,boltzmann,energy,← Finset.sum_coe_sort,Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [powers,monomial_add,vertex_eval,vertex_eval,coupling,value,value]
  ring

theorem mass_eq (β : ℝ) (D : Finset Site) (z : Site → ℝ) :
    mass β D z = numerator Finset.univ (powers D) (coupling β D z) 0 := by
  simp only [mass,numerator,← w_eq,show ∀ b : Assignment D, monomial 0 b = 1 by
    intro b; simp [monomial],mul_one]

theorem coupling_nonneg (hb : 0 ≤ β) (D : Finset Site) {z : Site → ℝ} (hz : 0 ≤ z) :
    0 ≤ coupling β D z :=
  fun _ => mul_nonneg hb (mul_nonneg (hz _) (hz _))

theorem coupling_mono (hb : 0 ≤ β) (D : Finset Site) {z z' : Site → ℝ}
    (hz : 0 ≤ z) (h : z ≤ z') : coupling β D z ≤ coupling β D z' :=
  fun _ => mul_le_mul_of_nonneg_left
    (mul_le_mul (h _) (h _) (hz _) ((hz _).trans (h _))) hb

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Amplitude
end
