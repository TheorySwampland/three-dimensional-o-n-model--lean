module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Cluster.Limit
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Reduce the charge at a marked configuration to a charge for
one input at a larger radius. All splittings of the old marks are
held fixed while inserting the final stress. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Forecast

open QFTInfra.Foundation Critical NonGaussian MeasureTheory Filter Metric
open Selection.Network.Mobius (Table)
open Selection.Network.Eliminate.Origin.Cap
open Selection.Network.Eliminate.Origin.Cap.Traction
open Selection.Threshold (Fiber)
open Thermal.Exclusion.Detection.Positive.Cross (Frame)
open Thermal.Dose.Transport.Physical (Heats)
open UniqueCFT.Entropy.PulseWord.Algebra (Conjugation)
open Equator.Peak.Wall.Width (Reading)
open Planar.Stress.Fixed (Observable IsBoundedObservable prediction)
open scoped Topology InnerProductSpace

namespace Experiment

variable {u : Ultrafilter ℕ} {P : Fiber} [CompleteSpace P.E]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (E : Experiment u P H) {n : ℕ} {z : Config 2 n} {v : ℝ → H} {x : H}
    {B t a : ℝ} {Λ : Table →ₗ[ℝ] ℝ}

open Thermal.Exclusion.Delete.Exterior hiding cut
open Thermal.Exclusion.Delete.Exterior.Shell (Slots Entry Valid)
open Thermal.Exclusion.Delete.Exterior.Shell.Flow (Ready chart)
open Window (point centre extent budget probes)
open Packing (sites)

variable {ρ D L e : ℝ} {s : Slots}

open Thermal.Exclusion.Delete.Exterior.Shell (region velocity)
open Thermal.Exclusion.Delete.Exterior.Shell.Flow (agreement inner_fixed shear)
open Thermal.Exclusion.Delete.Exterior.Shell.Flow renaming work → shearWork
open Planar.Stress (Tensor)
open Planar.Stress.Fixed (contraction)
open scoped ContDiff

variable {y : Point 2}

open Flux (charge density enlarge enlarge_smooth enlarge_compact enlarge_slope)
open Thermal.Exclusion.Delete.Exterior.Shell.Flow (velocity_smooth)
open Selection.Network.Mobius.Table (place)
open Thermal.Exclusion.Detection

variable {d : ℝ} {η : Fin n → Mark} {w : H} {q : ℕ → ℕ} {Z : Table}

def layer (η : Fin n → Mark) (z : Config 2 n) (e : ℝ) : Table :=
  array E.Δ E.W (fun _ => e) η z

structure AtShell (t d : ℝ) (Z : Table) (x : H) (T : Point 2 → Tensor) : Prop where
  continuous : ∀ y ∈ shell d, ContinuousAt T y
  limit : ∀ y ∈ shell d, ∀ i j, Tendsto
    (fun r => E.test t (place y (seed E.Δ E.W r (.inr (i,j))) * Z) x)
    (𝓝[>] 0) (𝓝 (T y i j))

def Outer (a d : ℝ) (q : ℕ → ℕ) (x w : H) : Prop :=
  ∀ Z B, 0 < B → Mixing.Priced ↑u q (E.family Z) B →
    ∃ T, E.AtShell (a/4) d Z x T ∧ charge T (velocity a) (enlarge d) + E.test (a/4) Z w = 0

theorem layer_limit (hz : E.Clear t z) (η : Fin n → Mark) (x : H) :
    Tendsto (fun e => E.test t (E.layer η z e) x) (𝓝[>] 0) (𝓝 (E.mixed t η z x)) :=
  (E.limit hz η x).comp fine_diagonal

theorem atShell_limit {T : ℝ → Point 2 → Tensor}
    (hz : E.Clear t (Fin.cons y z))
    (h : ∀ᶠ e in 𝓝[>] (0:ℝ), E.AtShell t d (E.layer η z e) x (T e))
    (i j : Fin 3) :
    Tendsto (fun p : Point 2 × ℝ => T p.2 p.1 i j)
      (𝓝[shell d] y ×ˢ 𝓝[>] 0) (𝓝 (E.response t η z x y i j)) := by
  let f := 𝓝[shell d] y ×ˢ 𝓝[>] (0:ℝ)
  let g := f ×ˢ 𝓝[>] (0:ℝ)
  have hy : Tendsto (fun p : (Point 2 × ℝ) × ℝ => p.1.1) g (𝓝 y) :=
    ((tendsto_fst.mono_right nhdsWithin_le_nhds).comp tendsto_fst)
  have ha : Tendsto (fun p : (Point 2 × ℝ) × ℝ => p.1.2) g (𝓝[>] 0) :=
    tendsto_snd.comp tendsto_fst
  have hc := (cons_continuous continuous_id (continuous_const (y := z))).tendsto y
  have he := fine_cons (n := n) (tendsto_snd (f := f) (g := 𝓝[>] (0:ℝ)))
    (fine_diagonal.comp ha)
  have h₀ := (E.joint hz (Fin.cons (.inr (i,j)) η) x).comp ((hc.comp hy).prodMk he)
  rw [Metric.tendsto_nhds]
  intro ε hε
  have h₁ := (Metric.tendsto_nhds.mp h₀ (ε/2) (half_pos hε)).curry
  have h₂ : ∀ᶠ p in f, p.1 ∈ shell d := tendsto_fst.eventually self_mem_nhdsWithin
  have h₃ : ∀ᶠ p in f, E.AtShell t d (E.layer η z p.2) x (T p.2) := tendsto_snd.eventually h
  filter_upwards [h₁,h₂,h₃] with p hp hy hp'
  refine lt_of_le_of_lt ?_ (half_lt_self hε)
  refine le_of_tendsto (((hp'.limit _ hy i j).dist
    (tendsto_const_nhds (x := E.response t η z x y i j)))) ?_
  filter_upwards [hp] with r hr
  simpa only [layer,Function.comp_apply,id_eq,array_cons,response_apply] using hr.le

variable {E} in
theorem Outer.balance (ho : E.Outer a d q x w) (hd : 0 < d) (hz : E.Clear (a/4) z)
    (hy : ∀ y ∈ shell d, E.Clear (a/4) (Fin.cons y z))
    (hp : ∃ B > (0:ℝ), ∀ᶠ e in 𝓝[>] (0:ℝ), Mixing.Priced ↑u q (E.family (E.layer η z e)) B) :
    E.Balance a d η z x w := by
  classical
  obtain ⟨B,hB,h⟩ := hp
  let P (e : ℝ) (T : Point 2 → Tensor) :=
    E.AtShell (a/4) d (E.layer η z e) x T ∧
      charge T (velocity a) (enlarge d) + E.test (a/4) (E.layer η z e) w = 0
  let T (e : ℝ) := if he : ∃ T, P e T then he.choose else 0
  have hT : ∀ᶠ e in 𝓝[>] (0:ℝ), P e (T e) := by
    filter_upwards [h] with e he
    have h' : ∃ T, P e T := ho _ B hB he
    rw [show T e = h'.choose from dite_eq_left h']
    exact h'.choose_spec
  have h₁ := hT.mono fun _ he => he.1
  have h₂ := charge_limit hd (h₁.mono fun _ he => he.continuous)
    (fun _ h => E.atShell_limit (hy _ h) h₁) a
  exact tendsto_nhds_unique (h₂.add (E.layer_limit hz η w))
    (tendsto_const_nhds.congr' (hT.mono fun _ he => he.2.symm))

def middle : ℕ → ℕ := E.boxRadius (6144*E.b) (mul_pos (by norm_num) E.positive)

omit [CompleteSpace H] [CompleteSpace P.E] in
theorem middle_ratio : Tendsto (fun i => (E.middle i:ℝ)/E.N i) u (𝓝 (192*E.b)) := by
  rw [show 192*E.b = 6144*E.b/32 by ring]
  exact E.box_ratio _

omit [CompleteSpace P.E] [CompleteSpace H] in
theorem slot_price (hρ : 2^32 < ρ) (hr : Ready ρ t) (hs : Valid s) :
    ∃ B > (0:ℝ), ∀ᶠ e in 𝓝[>] (0:ℝ),
      Mixing.Priced ↑u E.middle (E.family (E.layer (labels s) (centre E.b s ρ t) e)) B := by
  have hb := E.positive
  have hz : E.Clear (6144*E.b) (centre E.b s ρ t) :=
    ⟨by linarith only [hb],(E.centre_clear hρ hr hs).2.1,
      fun i => by linarith only [(Window.centre_norm hb hr hs i).2,hb]⟩
  obtain ⟨B,hB,h⟩ := E.priced_array hz
  have ht : Tendsto (fun e : ℝ => (centre E.b s ρ t,fun _ : Fin s.length => e))
      (𝓝[>] 0) (𝓝 (centre E.b s ρ t) ×ˢ fine s.length) :=
    tendsto_const_nhds.prodMk fine_diagonal
  exact ⟨B,hB,(ht.eventually h).mono fun _ he => he (labels s)⟩

theorem varies (hρ : 2^32 < ρ) (hr : ∀ t ∈ Set.Icc (0:ℝ) 1, Ready ρ t)
    (hv : ∀ t ∈ Set.Icc (0:ℝ) 1,
      ∃ w, HasDerivAt (Contour.wave E.J E.l E.p (ρ*E.b) x) w t ∧
        E.Outer (ρ*E.b) (8192*E.b) E.middle
          (Contour.wave E.J E.l E.p (ρ*E.b) x t) w) :
    E.Varies ρ x := by
  intro s hs t ht
  obtain ⟨w,hw,ho⟩ := hv t ht
  have hb := E.positive
  have hd : 0 < 8192*E.b := by positivity
  have hz := E.centre_clear hρ (hr t ht) hs
  refine ⟨w,hw,ho.balance hd hz ?_ (E.slot_price hρ (hr t ht) hs)⟩
  intro y hy
  obtain ⟨hl,hu⟩ := shell_bounds hd hy
  refine E.collar_clear hz (by linarith only [hb]) (fun i => ?_)
    (by linarith only [hb,E.slot_gap hρ]) hl hu
  linarith only [(Window.centre_norm hb (hr t ht) hs i).2,hb]

theorem test_empty (ht : 256*E.b < t) (x : H) :
    E.mixed t (Fin.elim0 : Fin 0 → Mark) 0 x = E.test t 1 x := by
  refine tendsto_nhds_unique (E.layer_limit (E.empty_clear ht 0) _ x)
    (tendsto_const_nhds.congr fun e => ?_)
  simp only [layer,array,Finset.univ_eq_empty,Finset.prod_empty]

omit [CompleteSpace H] [CompleteSpace P.E] in
theorem empty_shell (ht : 128*d < t) (hd : 32*E.b < d) (hy : y ∈ shell d) :
    E.Clear t (Fin.cons y (0 : Config 2 0)) := by
  have hb := E.positive
  have hz := E.empty_clear (t := t) (by linarith) 0
  obtain ⟨hl,hu⟩ := shell_bounds (by linarith : 0 < d) hy
  exact E.collar_clear hz (by linarith only [hd,hb]) (fun i => i.elim0) ht hl hu

theorem single_limit (ht : 128*d < t) (hd : 32*E.b < d) (hy : y ∈ shell d)
    (x : H) (i j : Fin 3) :
    Tendsto (fun e => E.test t (place y (seed E.Δ E.W e (.inr (i,j)))) x) (𝓝[>] 0)
      (𝓝 (E.response t (Fin.elim0 : Fin 0 → Mark) 0 x y i j)) := by
  refine (E.layer_limit (E.empty_shell ht hd hy) (Fin.cons (.inr (i,j)) Fin.elim0) x).congr
    fun e => ?_
  simp only [layer,array,Fin.prod_univ_succ,Finset.univ_eq_empty,Finset.prod_empty,mul_one,
    Fin.cons_zero]

end Experiment
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Forecast
end
