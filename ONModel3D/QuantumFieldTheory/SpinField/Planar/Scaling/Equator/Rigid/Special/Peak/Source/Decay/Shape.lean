module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Decay.Physical
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Cloud.Pair
import Mathlib.Tactic.Linarith

/-! The mask can be any continuous cutoff centered on a leg,
including a cutoff brought back from a second chart. Its
plateau and support are measured in the original chart. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Decay

open Filter MeasureTheory Real Set Cloud
open QFTInfra.Foundation (Point Config)
open scoped Topology
open Critical Stress.Fixed
open Mixed (Symbol Table)
open Equator.Quiet.Profile.Insertion (Frame cut cut_one cut_smooth cut_mem cut_zero)

abbrev Mask := Point 2 → ℝ

structure Shape (r : ℝ) (a : Mask) : Prop where
  pos : 0 < r
  range : ∀ x, a x ∈ Icc (0:ℝ) 1
  inner : ∀ x, ‖x‖ ≤ r/2 → a x = 1
  outer : ∀ x, 8*r ≤ ‖x‖ → a x = 0
  continuous : Continuous a

variable {m : ℕ} {δ M r : ℝ} {y : Config 2 m} {f : Point 2 → ℝ} {a : Fin m → Mask}

theorem round (hr : 0 < r) : Shape r (cut r) :=
  ⟨hr,cut_mem r,fun _ hx => cut_one hr (hx.trans (half_le_self hr.le)),
    fun _ hx => cut_zero hr (by linarith only [hx,hr]),(cut_smooth _).continuous⟩

def perforate (y : Config 2 m) (a : Fin m → Mask) (f : Point 2 → ℝ) (x : Point 2) :=
  f x * ∏ i, (1 - a i (x-y i))

variable {b : Fin m → ℝ}

theorem perforate_le (ha : ∀ i, Shape (b i) (a i)) (y : Config 2 m) (f : Point 2 → ℝ)
    (x : Point 2) : |perforate y a f x| ≤ |f x| := by
  rw [perforate,abs_mul,Finset.abs_prod]
  apply mul_le_of_le_one_right (abs_nonneg _)
  refine Finset.prod_le_one₀ (fun _ _ => abs_nonneg _) fun i _ => ?_
  have hi := (ha i).range (x-y i)
  rw [abs_le]
  constructor <;> linarith only [hi.1,hi.2]

theorem hollow (hf : Hollow 1 M (Fin.elim0 : Config 2 0) f) (ha : ∀ i, Shape (b i) (a i))
    (hd : δ ∈ Ioc (0:ℝ) 1) (hy : Pairwise fun i j => δ ≤ dist (y i) (y j))
    (hb : ∀ i, δ ≤ b i/2) : Hollow δ M y (perforate y a f) := by
  refine ⟨hd,hf.positive,hy,?_,?_,fun x => (perforate_le ha y f x).trans (hf.bound x)⟩
  · intro i x hx
    by_contra! h
    rw [dist_comm,dist_eq_norm] at h
    have he := (ha i).inner _ (h.le.trans (hb i))
    exact hx (mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ i)
      (sub_eq_zero.mpr he.symm)))
  refine hf.measurable.mul (Finset.measurable_prod _ fun i _ => ?_)
  exact (continuous_const.sub ((ha i).continuous.comp
    (continuous_id.sub continuous_const))).measurable

theorem truncated (hf : Applied M f) (ha : ∀ i, Shape (b i) (a i))
    (hd : δ ∈ Ioc (0:ℝ) 1) (hy : Pairwise fun i j => δ ≤ dist (y i) (y j))
    (hb : ∀ i, δ ≤ b i/2) : Truncated δ M y (perforate y a f) := by
  have h := hollow hf.1.1 ha hd hy hb
  obtain ⟨R,hr⟩ := hf.compact
  exact ⟨h,R,hd,h.positive,hy,h.away,fun x hx => hr.1.support x (left_ne_zero_of_mul hx),
    h.measurable,fun x => (perforate_le ha y f x).trans (hr.1.bound x)⟩

theorem updated {u : Ultrafilter ℕ} {g : ℕ → Point 2 → ℝ} {z : ℕ → Config 2 m}
    (hg : tracks u g f) (hz : Tendsto z u (𝓝 y)) (ha : ∀ i, Shape (b i) (a i)) :
    tracks u (fun i => perforate (z i) a (g i)) (perforate y a f) := by
  intro x v hv
  refine (hg _ _ hv).mul (tendsto_finsetProd _ fun i _ => ?_)
  exact (((ha i).continuous.tendsto _).comp
    (hv.sub (tendsto_pi_nhds.mp hz i))).const_sub 1

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Decay
end
