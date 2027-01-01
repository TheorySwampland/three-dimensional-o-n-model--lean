module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Survey.Independence
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Production.Table
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The determinant tests for each coefficient control the test norm of the discrepancy. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet

open Filter Finset Real WordJet PowerSeries Critical Reference
open Meet.Erase (inputs rows)
open Meet.Reading (project)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open scoped Classical Topology

variable {A X I J : Type} [Fintype A] [Fintype I] [Fintype J]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    {U : ℤ → Reference.Expansion ℕ A X} {s : ℕ} {n : ℤ} {x : X}
    {m t H : ℕ} {K : Channel (width m) A} {S : Finset Site} {u : Site}

variable (h : Baseline U s n) (x : X) (a : inputs K (Survey.ring u H) t ⊆ S)
    (P : Kernel (↥S → A) I) (V : Kernel (↥S → A) J)

theorem variation_eq :
    (table h S x).variation (channel K a) P V =
      Survey.shellVariation K a P.prob V.prob U s n := by
  simp only [Survey.shellVariation,Model.variation,Fintype.sum_prod_type,Model.independent,
    Model.charge,Kernel.join,joint,channel,table_mass]

theorem cost_le {r : ℝ} (hr : 0 ≤ r) (hu : r ≤ 1) (k : ℕ) :
    (table h S x).cost (channel K a) P V k r ≤
      ∑ i ∈ range (k+1), Survey.determinant K a P.prob V.prob U s n x i 1 := by
  generalize hQ : table h S x = Q
  let T := channel K a
  let D (z : (↥(Survey.ring u H) → A) × I × J) :=
    Q.tilt (joint T P V) z * Q.tilt T z.1 -
      Q.tilt (T.join V) (z.1,z.2.2) * Q.tilt (T.join P) (z.1,z.2.1)
  refine le_trans (b := ∑ z, Q.charge (joint T P V) z * testNorm k 1 (D z))
    (sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (norm_scale hr hu _ _) (Q.charge_nonneg ..)) ?_
  simp only [testNorm,radius_eq,realNorm_eq,abs_one,one_pow,mul_one,mul_sum]
  rw [sum_comm]
  unfold D T
  rw [← hQ]
  simp only [Survey.determinant,Fintype.sum_prod_type,Model.charge,Model.tilt,Kernel.join,joint,
    channel,table_mass,table_density,pow_one,le_refl]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet
end

/-! Use one filter for the common stage and shell depth, including at the last available depth. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet

open Filter Finset Real WordJet PowerSeries Critical Reference
open Meet.Erase (inputs rows)
open Meet.Reading (project)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open scoped Classical Topology

variable {A X I J : Type} [Fintype A] [Fintype I] [Fintype J]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    {U : ℤ → Reference.Expansion ℕ A X} {s : ℕ} {n : ℤ} {x : X}
    {m t H : ℕ} {K : Channel (width m) A} {S : Finset Site} {u : Site}

open scoped Filter

def late (l : Filter ℕ) (T : ℕ → ℕ) :=
  (l ×ˢ (atTop : Filter ℕ)) ⊓ 𝓟 {a : ℕ × ℕ | a.2 ≤ T a.1}

variable {l : Filter ℕ} {T : ℕ → ℕ} {f : ℕ → ℕ → Prop}

theorem later_iff : (∀ᶠ a in late l T, f a.1 a.2) ↔
    ∃ D, ∀ᶠ s in l, ∀ j ∈ Icc D (T s), f s j := by
  rw [late,eventually_inf_principal]
  constructor
  · intro h
    obtain ⟨u,hu,v,hv,he⟩ := mem_prod_iff.mp h
    obtain ⟨D,hD⟩ := mem_atTop_sets.mp hv
    refine ⟨D,?_⟩
    filter_upwards [hu] with s hs j hj
    obtain ⟨ha,hb⟩ := mem_Icc.mp hj
    exact he (show (s,j) ∈ u ×ˢ v from ⟨hs,hD _ ha⟩) hb
  rintro ⟨D,hD⟩
  filter_upwards [tendsto_fst.eventually hD,tendsto_snd.eventually
    (eventually_ge_atTop D)] with a h₁ h₂ h₃
  exact h₁ a.2 (mem_Icc.mpr ⟨h₂,h₃⟩)

theorem late_high : Tendsto Prod.snd (late l T) atTop :=
  tendsto_snd.mono_left inf_le_left

theorem late_stage : Tendsto Prod.fst (late l T) l :=
  tendsto_fst.mono_left inf_le_left

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet
end

/-! Choose a single precision for the finitely many coefficient tests. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet

open Filter Finset Real WordJet PowerSeries Critical Reference
open Meet.Erase (inputs rows)
open Meet.Reading (project)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open scoped Classical Topology

variable {A X I J : Type} [Fintype A] [Fintype I] [Fintype J]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    {U : ℤ → Reference.Expansion ℕ A X} {s : ℕ} {n : ℤ} {x : X}
    {m t H : ℕ} {K : Channel (width m) A} {S : Finset Site} {u : Site}

theorem precision (M : ℝ) (k : ℕ) :
    ∃ N : ℕ, ∀ᶠ j : ℕ in atTop,
      (∑ _i ∈ range (k+1), exp (-(N:ℝ)*j)) ≤ (exp (M*j)^8)⁻¹ ∧
      exp (-(N:ℝ)*j) ≤ (exp (M*j)^8)⁻¹ := by
  obtain ⟨N,hN⟩ := exists_nat_gt (8*M+1)
  refine ⟨N,?_⟩
  filter_upwards [eventually_ge_atTop k] with j hj
  have hs : (k:ℝ) + 1 ≤ exp j :=
    (add_le_add (Nat.cast_le.mpr hj) le_rfl).trans (Real.add_one_le_exp _)
  have hh : exp j * exp (-(N:ℝ)*j) ≤ (exp (M*j)^8)⁻¹ := by
    rw [← exp_add,← exp_natCast_mul,← exp_neg,exp_le_exp]
    push_cast
    linarith only [mul_le_mul_of_nonneg_right hN.le (Nat.cast_nonneg (α := ℝ) j)]
  constructor
  · simp only [sum_const,card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
    exact (mul_le_mul_of_nonneg_right hs (exp_pos _).le).trans hh
  exact (le_mul_of_one_le_left (exp_pos _).le
    (one_le_exp_iff.mpr (Nat.cast_nonneg j))).trans hh

theorem large_price {M : ℝ} (hM : 0 < M) :
    ∀ᶠ j : ℕ in atTop, 16 ≤ exp (M*j) := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (16/M)] with j hj
  have he := (div_le_iff₀ hM).mp hj
  exact le_trans (by linarith only [he] : (16:ℝ) ≤ M*j+1) (Real.add_one_le_exp _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet
end

/-! Uniform requirements for sparse inner and annular observations, with arbitrary private exterior. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet

open Filter Finset Real WordJet PowerSeries Critical Reference
open Meet.Erase (inputs rows)
open Meet.Reading (project)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open scoped Classical Topology

variable {A X I J : Type} [Fintype A] [Fintype I] [Fintype J]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    {U : ℤ → Reference.Expansion ℕ A X} {s : ℕ} {n : ℤ} {x : X}
    {m t H : ℕ} {K : Channel (width m) A} {S : Finset Site} {u : Site}
variable {l : Filter ℕ} {N : ℕ → ℕ} {k B j : ℕ} {α δ r M : ℝ}

structure Opening (K : Channel (width m) A) (B j : ℕ) (t H : ℕ) (u : Site)
    (a : inputs K (Survey.ring u H) t ⊆ S)
    (P : Kernel (↥S → A) I) (V : Kernel (↥S → A) J) : Prop where
  window : S ⊆ box ⌈exp (B*(j:ℝ))⌉₊
  height : j^3 ≤ H
  depth : t+1 ≤ B*j
  size : (H:ℝ) ≤ exp (B*(j:ℝ))
  position : ‖u‖ ≤ exp (B*(j:ℝ))
  sides : Survey.Sides m t H u P.prob V.prob
  annulus : ∃ n ≤ B*j, Survey.Sensed K (j^B) n (channel K a).prob
  inner : ∃ n ≤ B*j, Survey.Sensed K (j^B) n ((channel K a).join P).prob

structure Production (l : Filter ℕ) (N : ℕ → ℕ) (K : Channel (width m) A)
    (U : ℤ → Reference.Expansion ℕ A X) : Prop where
  broad : Survey.Broad l N U
  sparse : Survey.Sparse l N K U
  variation : Survey.Independence l N K U
  split : Survey.Separation l N K U

def Transferable (K : Channel (width m) A) (B j k : ℕ) (r δ η : ℝ)
    (Q : Model (↥S → A)) :=
  ∀ {I J : Type} [Fintype I] [Fintype J]
    {t H : ℕ} {u : Site} {a : inputs K (Survey.ring u H) t ⊆ S}
    {P : Kernel (↥S → A) I} {V : Kernel (↥S → A) J},
    Opening K B j t H u a P V → Q.Accurate (channel K a) P V k r δ η

omit [Fintype A] in
theorem Kernel.privateLaw (P : Kernel (↥S → A) I) : Survey.privateLaw P.prob :=
  ⟨P.nonneg,P.total⟩

theorem test_le (ha : 0 < α) (k j : ℕ) : Arm.test α k j ≤ 1 :=
  exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr (by positivity)) (Nat.cast_nonneg _))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet
end
