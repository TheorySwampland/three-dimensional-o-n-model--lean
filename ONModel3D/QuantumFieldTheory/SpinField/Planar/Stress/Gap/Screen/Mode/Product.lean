module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Screen.Mode.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Screen.Average

/-! # A separated magnetic monomial from a product of lattice averages -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Screen.Mode

open Critical NonGaussian MeasureTheory Filter Scaling
open Critical.Interaction hiding radius
open QFTInfra.Foundation QFTInfra.CFT QFTInfra.Field.CorrelationFunction
open Construction
open Construction.Response (mesh mesh_val mesh_vanishing)
open Insertion.Radial
open scoped Topology InnerProductSpace Classical

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ A C ε δ ρ t : ℝ}
    {F G : Point 2 → Point 2} {φ ψ : Point 2 → ℝ}
    {n : ℕ → ℕ} {m k r d : ℕ}

structure Target where
  size : ℕ
  color : Fin size → Fin 2
  odd : ∀ i, Odd (Finset.univ.filter fun j => color j = i).card
  position : Config 2 size
  domain : Domain position

def mark (K : Kernel 2) (Δ : ℝ) (p : Target) : Hilbert K Δ :=
  point K Δ (Transport.inner 64) (Transport.innerWeight Δ 64) p.color p.position

def window (z : Spacing → Spacing) (r : ℕ) (D : Finset Site) (x : Site) : ℝ :=
  if x ∈ D then (z (mesh r)).val / D.card else 0

theorem window_nonnegative (z : Spacing → Spacing) (r : ℕ) (D : Finset Site) (x : Site) :
    0 ≤ window z r D x :=
  ite_nonneg (div_nonneg (z _).property.le (Nat.cast_nonneg _)) le_rfl

theorem window_total {D : Finset Site} (z : Spacing → Spacing)
    (hs : D ⊆ shell r) (hd : 0 < D.card) :
    ∑ x : ↥(shell r), window z r D x.val = (z (mesh r)).val := by
  refine Eq.trans (Finset.sum_attach (shell r) (window z r D)) ?_
  rw [← Finset.sum_subset hs
    (show ∀ x ∈ shell r, x ∉ D → window z r D x = 0 from fun _ _ hn => ite_eq_right hn)]
  rw [Finset.sum_congr rfl (show ∀ x ∈ D, window z r D x = (z (mesh r)).val / D.card
    from fun _ hx => ite_eq_left hx), Finset.sum_const, nsmul_eq_mul,
    mul_div_cancel₀ _ (Nat.cast_pos.mpr hd).ne']

def product (z : Spacing → Spacing) (p : Target) (r : ℕ) (D : Fin p.size → Finset Site)
    (hs : ∀ i, D i ⊆ shell r) : Monomial r where
  degree := p.size
  color := p.color
  weight i := window z r (D i)
  support i _ hx := ite_eq_right (fun h => hx (hs i h))

theorem product_odd (p : Target) (D : Fin p.size → Finset Site)
    (hs : ∀ i, D i ⊆ shell r) : (product z p r D hs).OddBoth :=
  p.odd

theorem product_bound {p : Target} {D : Fin p.size → Finset Site}
    (hs : ∀ i, D i ⊆ shell r)
    (hc : ∀ i, (z (mesh r)).val / (D i).card ≤ C / Report.unit ν r) :
    (product z p r D hs).Bound ν p.size C := by
  refine ⟨le_rfl, ?_⟩
  intro i x
  change |window z r (D i) x| ≤ _
  rw [abs_of_nonneg (window_nonnegative ..)]
  by_cases hx : x ∈ D i
  · rw [window, ite_eq_left hx]
    exact hc _
  · rw [window, ite_eq_right hx]
    exact (div_nonneg (z _).property.le (Nat.cast_nonneg _)).trans (hc i)

variable {p : Target} {D : Fin p.size → Finset Site}

theorem product_nonneg (z : Spacing → Spacing) (hs : ∀ i, D i ⊆ shell r)
    (x : Fin p.size → ↥(shell r)) : 0 ≤ coefficient z (product z p r D hs) x :=
  div_nonneg (Finset.prod_nonneg fun _ _ => window_nonnegative _ _ _ _)
    (pow_nonneg (z _).property.le _)

theorem product_mass (z : Spacing → Spacing) (hs : ∀ i, D i ⊆ shell r)
    (hd : ∀ i, 0 < (D i).card) :
    (∑ x, coefficient z (product z p r D hs) x) = 1 := by
  have he (i) : ∑ x : ↥(shell r), window z r (D i) x.val = (z (mesh r)).val :=
    window_total z (hs i) (hd i)
  change (∑ x : Fin p.size → ↥(shell r),
    (∏ i, window z r (D i) (x i).val) / (z (mesh r)).val ^ p.size) = 1
  rw [← Finset.sum_div]
  have hh := Fintype.prod_sum (fun i (x : ↥(shell r)) => window z r (D i) x.val)
  rw [← hh]
  simp only [he, Fin.prod_const, div_self (pow_pos (z (mesh r)).property p.size).ne']

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Screen.Mode
end
