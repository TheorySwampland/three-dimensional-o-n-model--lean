module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Flux.Pole.Project
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Filter.Grid.Result
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Primitive.Transfer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Orbit.Visit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! On any fixed multiplicative interval the grid eventually
lies inside a single visit. Polar transfer therefore gains a
uniform power strictly greater than two, on the full grid. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Flux.Pole

open Critical Filter MeasureTheory NonGaussian Real Set
open Equator.Quiet.Profile.Primitive (Access Control access)
open Axis.Purity.Insert (Grid Column)
open Stress.Fixed (Observable IsBoundedObservable prediction)
open WallFilter (Reading Polar m)
open WallFilter.Average (contract vector)
open Thermal.Exclusion.Detection.Mixing (Priced)
open Selection.Speed (spacing)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {hν : IsFreeBoundaryState betaChi ν}
    {u : Ultrafilter ℕ} {t : ℕ → ℝ} (g : Grid hν u t)
    {d v : ℝ}

def wall (t : ℕ → ℝ) (r : ℝ) (i : ℕ) := ⌊r * exp (t i)⌋₊

def Cost (u : Ultrafilter ℕ) (t : ℕ → ℝ) (d P : ℝ)
    (V : ℕ → Fin 3 → Observable) : Prop :=
  ∀ k, Priced ↑u (wall t d) (fun i => V i k) P

def Transfer (u : Ultrafilter ℕ) (t : ℕ → ℝ) (v C η : ℝ) : Prop :=
  ∀ d : ℝ, 0 < d → 2*d ≤ v → ∀ P : ℝ, ∀ V, Cost u t d P V →
    Cost u t v (C * d^(2+η) * P) (fun i => vector (V i))

private theorem formula (c : Control) (hd : 0 < d) (hv : 0 < v) (s : ℝ) :
    exp (-(2+4*c.δ) * (s+log v-(s+log (2*d)))) =
      v^(-(2+4*c.δ)) * (2:ℝ)^(2+4*c.δ) * d^(2+4*c.δ) := by
  rw [show -(2+4*c.δ) * (s+log v-(s+log (2*d))) =
    log v * (-(2+4*c.δ)) + log (2*d) * (2+4*c.δ) by ring,
    exp_add,← rpow_def_of_pos hv,← rpow_def_of_pos (by positivity : 0 < 2*d),
    mul_rpow (by norm_num) hd.le,mul_assoc]

theorem available (K : Column g) (hP : g.Q ∈ primaryLaws ν g.F g.p) (hv : 0 < v) :
    ∃ C > (0:ℝ), ∃ η > (0:ℝ), Transfer u t v C η := by
  have hh := WallFilter.filters hν g.raw g.probe (isCompact_singleton (x := g.Q))
    (singleton_subset_iff.mpr hP)
  obtain ⟨c,_,O,hO,T,hc⟩ := access hh 0
  let A := c.C * exp ((2+4*c.δ)*c.span) * v^(-(2+4*c.δ)) * (2:ℝ)^(2+4*c.δ) * 3 * c.C
  have hpos := c.pos
  refine ⟨A,by unfold A; positivity,4*c.δ,mul_pos (by norm_num) c.gap.1,?_⟩
  intro d hd hle P V hV k
  have hd' : 0 < 2*d := by positivity
  have hl : Tendsto (fun i => law ν g.F (probeUnit ν g.F g.p) (spacing (t i))) atTop (𝓝 g.Q) := by
    refine g.limit.congr fun i => ?_
    have he : g.a i = spacing (t i) := Subtype.ext (by rw [g.scale]; exact (Real.exp_neg _).symm)
    rw [he]
  let U := (law ν g.F (probeUnit ν g.F g.p)) ⁻¹' O
  have hu : U ∈ atBot ⊓ comap (law ν g.F (probeUnit ν g.F g.p)) (𝓝 g.Q) :=
    mem_inf_of_right (preimage_mem_comap (hO _ (mem_singleton _)))
  have hw := Equator.Orbit.fixed_window hν g.raw g.probe g.speed hl K.scales hu
    (|log (2*d)| + |log v|) one_pos
  have ht := tendsto_atTop_add_const_right (u : Filter ℕ) (log d) g.tends
  filter_upwards [eventually_all.mpr hV,hw.filter_mono g.large,ht.eventually_ge_atTop T]
    with i hi hi' hT
  have hx : t i + log (2*d) ≤ t i + log v := add_le_add_right (log_le_log hd' hle) _
  have hu' := add_le_add_right (log_le_log hd (show d ≤ 2*d by linarith)) (t i)
  have hd₀ : exp (t i + log d) = d*exp (t i) := by rw [exp_add,exp_log hd,mul_comm]
  have he : exp (t i + log (2*d)) = 2*d*exp (t i) := by rw [exp_add,exp_log hd',mul_comm]
  have he' : exp (t i + log v) = v*exp (t i) := by rw [exp_add,exp_log hv,mul_comm]
  have h₂ : 2*d*exp (t i)/2 = d*exp (t i) := by ring
  have hb := fun j => (hi j).1
  have hs := fun j => (hi j).2.1
  have hlim (x : ℝ) (h : x ∈ Icc (t i+log (2*d)) (t i+log v)) :
      (law ν g.F (probeUnit ν g.F g.p) ∘ spacing) x ∈ O := by
    have hy : |x-t i| ≤ |log (2*d)| + |log v| := abs_le.mpr
      ⟨by linarith [h.1,neg_le_abs (log (2*d)),abs_nonneg (log v)],
       by linarith [h.2,le_abs_self (log v),abs_nonneg (log (2*d))]⟩
    have hz := (hi' (x-t i) hy).1
    rwa [show t i + (x - t i) = x by ring] at hz
  have hread (j) : Reading ν (exp (t i + log (2*d))/2) (vector (V i) j) := by
    rw [he,h₂]
    exact vector_reading hν _ hb hs j
  have hz := hc.polar_transfer (hT.trans hu') hx hlim hread (projected hb hs)
  have hstep := hc.large _ hT
  rw [hd₀] at hstep
  rw [he,he',formula c hd hv] at hz
  have hn : 0 < ⌊d*exp (t i)⌋₊ := Nat.floor_pos.mpr (by linarith)
  have hcost : m (d*exp (t i)) (V i) ≤ 3*P := by
    refine (Finset.sum_le_sum (s := Finset.univ) (fun j _ => (hi j).2.2)).trans_eq ?_
    simp
  have hfirst := (contract hb hn hs).trans hcost
  have hprice : m (2*d*exp (t i)) (vector (V i)) ≤ c.C * (3*P) := by
    have hbound (j) := hc.transfer _ hT _ (show Reading ν (exp (t i + log d)) (vector (V i) j)
      by rw [hd₀]; exact vector_reading hν _ hb hs j) _ (exp_le_exp.mpr hu')
    simp only [hd₀,he] at hbound
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hfirst hpos.le)
    rw [m,m,Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ => hbound j
  have hread' := (hread k).mono ((half_le_self (exp_pos _).le).trans (exp_le_exp.mpr hx))
  rw [he'] at hread'
  refine ⟨hread'.bounded,hread'.support,(WallFilter.prediction_le_m _ _ _).trans (hz.trans ?_)⟩
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hprice (by positivity))
    hpos.le).trans_eq ?_
  unfold A
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Flux.Pole
end
