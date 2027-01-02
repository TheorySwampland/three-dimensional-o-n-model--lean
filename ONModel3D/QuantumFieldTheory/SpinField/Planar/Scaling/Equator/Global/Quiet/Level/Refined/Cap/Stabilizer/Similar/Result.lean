module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Stabilizer.Similar.Compare
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Stabilizer.Similar.Head
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Stabilizer.Swap.Limit

/-! For unrelated dyadic phases and any positive scale ratio, the physical annular edges agree. Arbitrary measurements at the original unshifted levels therefore have vanishing discrepancy. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Stabilizer.Similar

open Set Metric Filter
open Cap.Window (ring)
open Swap (Narrow Clearance)
open Refined.Congruence (Scene Priced spaced prices)
open Refined.Dyadic (step)
open Refined.Cell (envelope)
open Refined.Transverse (Circles)
open UniqueCFT.Geometry.Wedge (Motion conjugate)
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Modular.Inclusion (Ground)
open scoped Topology

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {x : H} {U : Motion H}
    {s s' u α b δ δ' i o a a' m r R R' η η' t t' : ℝ} {c : ℂ}
    {K K' : Finset (ℂ × ℝ)} {j k : ℕ}

local notation "T" => ring c i o
local notation "T'" => ring 0 (α*i) (α*o)
local notation "E" => ball c b
local notation "E'" => ball 0 (α*b)
local notation "P" => placed (planeNet G.net) s
local notation "P'" => placed (planeNet G.net) s'

variable [TopologicalSpace.SeparableSpace H]
    (h : Scene G x s u) (h' : Scene G (U x) s' u)
    (g : Pair (placed (planeNet G.net) s) u c b δ i o)
    (g' : Pair (placed (planeNet G.net) s') u 0 (α*b) δ' (α*i) (α*o))
    (hn : Narrow b i o) (hU : U G.vacuum = G.vacuum) (hα : 0 < α)
    (hc : ∀ A, IsOpen A → Bornology.IsBounded A →
      conjugate U (placed (planeNet G.net) s A) =
        placed (planeNet G.net) s' ((fun z => α • (z-c)) '' A))


variable (hd : t ∈ Ioo (1:ℝ) 2) (hd' : t' ∈ Ioo (1:ℝ) 2)
    (ha : Select.Aligned u t (ball c b)) (ha' : Select.Aligned u t' (ball 0 (α*b)))

theorem converge (h : Scene G x s u) (hb : 0 < b) (hd : t ∈ Ioo (1:ℝ) 2)
    (ha : Select.Aligned u t E) {v : ℕ → ℝ}
    (hv : ∀ᶠ n in atTop, Window.Sample P x G.vacuum u (step t (n+j)) E T (v n)) :
    Tendsto v atTop (𝓝 (Window.edge P x G.vacuum u (step t) E T)) := by
  have hw : Window.Series P x G.vacuum u (step t) E T (fun n => v (n-j)) := by
    unfold Window.Series
    filter_upwards [(tendsto_sub_atTop_nat j).eventually hv,eventually_ge_atTop j] with n hn hj
    rw [Nat.sub_add_cancel hj] at hn
    exact hn
  have ht := (Swap.converge h hb hd ha hw).comp (tendsto_add_atTop_nat j)
  exact ht.congr fun n => by simp

include h h' g g' hn hU hα hc hd hd' ha ha'

theorem edge :
    Window.edge P x G.vacuum u (step t) E T =
      Window.edge P' (U x) G.vacuum u (step t') E' T' := by
  obtain ⟨j,k,η,ht,hb⟩ := compare h h' g g' hn hU hα hc hd hd' ha ha'
  let good (n : ℕ) (v w : ℝ) := Window.Sample P x G.vacuum u (step t (n+j)) E T v ∧
    Window.Sample P' (U x) G.vacuum u (step t' (n+k)) E' T' w ∧ |v-w| ≤ η n
  have hp (n : ℕ) : ∃ v w, (∃ a b, good n a b) → good n v w := by
    by_cases hm : ∃ a b, good n a b
    · obtain ⟨a,b,hv⟩ := hm
      exact ⟨a,b,fun _ => hv⟩
    exact ⟨0,0,fun h => (hm h).elim⟩
  choose v w hw using hp
  have hv : ∀ᶠ n in atTop, good n (v n) (w n) := hb.mono fun n hn => hw n hn
  have h₁ := converge h hn.positive hd ha (j := j) (i := i) (o := o)
    (v := v) (hv.mono fun _ h => h.1)
  have h₂ := converge h' (mul_pos hα hn.positive) hd' ha' (j := k) (i := α*i) (o := α*o)
    (v := w) (hv.mono fun _ h => h.2.1)
  have hz : Tendsto (fun n => |v n-w n|) atTop (𝓝 0) :=
    squeeze_zero' (.of_forall fun _ => abs_nonneg _) (hv.mono fun _ h => h.2.2) ht
  exact sub_eq_zero.mp (abs_eq_zero.mp (tendsto_nhds_unique (h₁.sub h₂).abs hz))

theorem inner :
    Window.innerForm P G.vacuum u (step t) c b i o x =
      Window.innerForm P' G.vacuum u (step t') 0 (α*b) (α*i) (α*o) (U x) := by
  rw [Window.innerForm,Window.innerForm,Window.form,Window.form,Window.mass_unit h.unit,
    Window.mass_unit h'.unit,edge h h' g g' hn hU hα hc hd hd' ha ha']
  exact congrArg (· + Window.edge P' (U x) G.vacuum u (step t') E' T')
    (Similar.head hU hα hc h.unit h.vacuum b i o).symm

theorem limit {v w : ℕ → ℝ}
    (hv : Window.Series P x G.vacuum u (step t) E T v)
    (hw : Window.Series P' (U x) G.vacuum u (step t') E' T' w) :
    Tendsto (fun n => v n - w n) atTop (𝓝 0) := by
  have hv' := Swap.converge h hn.positive hd ha hv
  have hw' := Swap.converge h' (mul_pos hα hn.positive) hd' ha' hw
  have he := hv'.sub hw'
  rwa [edge h h' g g' hn hU hα hc hd hd' ha ha',sub_self] at he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Stabilizer.Similar
end
