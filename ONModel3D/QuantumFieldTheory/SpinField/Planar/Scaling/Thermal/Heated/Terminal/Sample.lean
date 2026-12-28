module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Terminal.Geometry
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Column

/-! Identify the dyadic endpoint sequence of the terminal word with
the original unnormalized short-distance samples. This fixes the
coordinates and the coefficients at both ends of every path. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Terminal

open Heat Origin Set Filter
open scoped Topology

def step (r : ℝ) (j : ℕ) : ℝ := dilation 0 j * r

variable {N : ℕ} {s d r Δ : ℝ} {P : FieldLaw 2} {x : Table N s} {i : Fin (2*x.n)}

theorem step_eq (r : ℝ) (j : ℕ) : step r j = r / 2^j := by
  rw [step,dilation,pow_zero,one_div,inv_mul_eq_div]

theorem step_antitone (hr : 0 < r) : Antitone (step r) := by
  intro i j hij
  rw [step_eq,step_eq]
  exact div_le_div_of_nonneg_left hr.le (by positivity) (pow_le_pow_right₀ one_le_two hij)

theorem step_pos (hr : r ∈ Ioc (0:ℝ) 1) (j : ℕ) : step r j ∈ Ioc (0:ℝ) 1 := by
  rw [step_eq]
  exact ⟨div_pos hr.1 (by positivity),(div_le_self hr.1.le (one_le_pow₀ one_le_two)).trans hr.2⟩

theorem step_zero (r : ℝ) : Tendsto (step r) atTop (𝓝 0) := by
  simp_rw [funext (step_eq r)]
  exact (tendsto_pow_atTop_atTop_of_one_lt one_lt_two).const_div_atTop r

def plain (x : Table N s) (P : FieldLaw 2) (Δ : ℝ) (i : Fin (2*x.n)) (r : ℝ) (j : ℕ) : ℝ :=
  (step r j) ^ (Δ*(2*x.n:ℕ)) * x.plain P (inward x.x (x.x i) (step r j))

def marked (x : Table N s) (P : FieldLaw 2) (Δ : ℝ) (i : Fin (2*x.n)) (r : ℝ) (j : ℕ) : ℝ :=
  (step r j) ^ (Δ*(2*x.n:ℕ)) * x.marked P (inward x.x (x.x i) (step r j))

def size (x : Table N s) (Δ : ℝ) : ℝ := span N ^ (Δ*(2*x.n:ℕ))

theorem size_ge (x : Table N s) (hΔ : 0 ≤ Δ) : 1 ≤ size x Δ :=
  Real.one_le_rpow (one_le_span N) (mul_nonneg hΔ (Nat.cast_nonneg _))

variable (hs : 1 ≤ s) (hr : 0 < r)
    (hsep : ∀ j k, j ≠ k → d ≤ dist (x.x j) (x.x k))
    (hcut : s ^ (-(N:ℝ)) ≤ r * d)

theorem coordinates (i : Fin (2*x.n)) (j : ℕ) :
    Heat.Geometry.enlarge (shrink x i hs hr hsep hcut).x Finset.univ i (dilation 0 j) =
      inward x.x (x.x i) (step r j) := by
  funext k
  change Fin (2*x.n) at k
  change Heat.Geometry.enlarge (inward x.x (x.x i) r) Finset.univ i _ k = _
  simp only [Heat.Geometry.enlarge, Finset.mem_univ, ite_true, inward,
    sub_self, smul_zero,add_zero,add_sub_cancel_left,smul_smul,step]

theorem coefficient (x : Table N s) (hr : 0 < r) (j : ℕ) (Δ : ℝ) :
    (dilation 0 j * (span N * r)) ^ (Δ*(2*x.n:ℕ)) =
      size x Δ * step r j ^ (Δ*(2*x.n:ℕ)) := by
  rw [mul_left_comm,Real.mul_rpow (zero_le_one.trans (one_le_span N))
    (mul_pos (dilation_pos _ _) hr).le]
  rfl

theorem plain_eq (i : Fin (2*x.n)) (j : ℕ) (P : FieldLaw 2) (Δ : ℝ) :
    let y := shrink x i hs hr hsep hcut
    y.raw Finset.univ i 0 Δ (span N*r) (y.plain P) j = size x Δ * plain x P Δ i r j := by
  dsimp only [Table.raw]
  rw [coordinates hs hr hsep hcut i j,Finset.card_univ,Fintype.card_fin]
  change _ ^ (Δ*(2*x.n:ℕ)) * _ = _
  rw [coefficient x hr j Δ,mul_assoc]
  rfl

theorem marked_eq (i : Fin (2*x.n)) (j : ℕ) (P : FieldLaw 2) (Δ : ℝ)
    (hz : 0 < x.denominator P) :
    let y := shrink x i hs hr hsep hcut
    y.raw Finset.univ i 0 Δ (span N*r) (y.paired P) j =
      (size x Δ * x.denominator P) * marked x P Δ i r j := by
  dsimp only [Table.raw]
  rw [coordinates hs hr hsep hcut i j,Finset.card_univ,Fintype.card_fin]
  change _ ^ (Δ*(2*x.n:ℕ)) * x.paired P _ = _
  rw [coefficient x hr j Δ,marked]
  change _ = _ * (_ * (x.paired P _ / x.denominator P))
  field_simp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Terminal
