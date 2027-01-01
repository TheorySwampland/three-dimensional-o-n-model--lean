module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Tail.Sample.Visit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Tail.Outer.Result
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The small angular probes have uniformly summable spatial tails along each convergent family of active parameters. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Lattice

open Filter Critical Real Set NonGaussian Stress.Fixed
open Construction.Mesh (Parameters)
open Selection.Observation.Estimate
open Discrete (vector signal)
open Discrete.Change.Coarse (trajectory)
open Selection.Speed (spacing)
open Peak Peak.Curvature
open Peak.Wall (Table Template)
open Equator.Quiet.Profile.Primitive (Control Family)
open Equator.Quiet.Profile.Insertion (Frame)
open Equator.Quiet.Profile.Insertion.Frame.Visit (windows span)
open Equator.Window.Ramp.Budget.Plan.Scale (State)
open Motion (WindowBound LengthPair window_bound)
open Tail.Scale (order)
open Tail.Sampling (factor_le)
open scoped Topology

variable {ν : State} {k : ℕ} {α κ A ξ t₀ K D d τ β P : ℝ}
    {Y : ℝ → FieldLaw 2} {F O O' : Set (FieldLaw 2)} {f : FieldLaw 2 → ℝ}
    {g : Control} {z : ℕ → Sample} {X : ℝ → ℝ → ℝ → Observable}
    {u : Ultrafilter ℕ}

theorem tails_of_rate (T : Equator.Quiet.Profile.Insertion.Rate ν)
    (hν : IsFreeBoundaryState betaChi ν) (hk : 4 ≤ (k:ℝ))
    (hc : ∃ b : ℝ, ∀ R ≥ b, ∀ N ≥ b, Construction.Mesh.Rotation.Control ν R N)
    (hr : Construction.Mesh.Root.Nets.Planes ν α) (hp : Parameters α κ) (hA : 1 < A)
    (hsize : κ*A*3 < 1) (hβ : 0 < β) (hP : 0 < P)
    (hu : Discrete.Change.Rigid.More.Uniform 2 ν (Construction.Mesh.Grid.Window.standard k hk)
      k D β P)
    {W : Template (signal (trajectory ν k hk D α κ A))}
    (h : Table (trajectory ν k hk D α κ A) W α κ ξ t₀ K)
    (hw : Discrete.Common.TensorWindow (trajectory ν k hk D α κ A) ξ)
    {E : Correction Y F O f (signal (trajectory ν k hk D α κ A)) t₀}
    (hξ : E.β+E.β < ξ)
    (hf : Family g ν Y O' (fun t => vector (spacing t) (trajectory ν k hk D α κ A t))
      (signal (trajectory ν k hk D α κ A)) t₀ E.β τ X) (hO : O ⊆ O')
    (hz : ∀ i, Sample.Valid E (z i)) (ht : Tendsto (Sample.depth ∘ z) atTop atTop)
    (hv : Tendsto (Sample.ν ∘ z) atTop (𝓝 0)) (hul : (u : Filter ℕ) ≤ atTop)
    (Z : Mixed.Table u ν (fun i => (z i).j) (stepReading E z (atVisit X z)))
    {a c l B : ℝ} (ha : 0 < a) (hac : a ≤ c) (hg : 16*c ≤ g.c)
    (hd : 0 < d) (hdc : Tail.Sampling.factor (order T)*d ≤ c) (hl : 0 < l) (hB : 0 < B)
    {L : LengthPair} :
    let V := fun t => vector (spacing t) (trajectory ν k hk D α κ A t)
    let w := limits E z a c d l B
    let H := frame ν V X z w
    let size := Sample.size E ∘ z
    ∀ q ∈ domain, ∀ y : ℕ → ℝ × ℝ, Tendsto y u (𝓝[domain] q) →
      (∀ᶠ h in 𝓝[>] (0 : ℝ), Separated u L H w size (Prod.fst ∘ y) (Prod.snd ∘ y) q.1 q.2 h) →
      ∀ ε > 0, ∀ n : ℝ, ∀ᶠ h in 𝓝[>] (0 : ℝ),
        Tails u H w size (Prod.fst ∘ y) (Prod.snd ∘ y) ε n h := by
  intro V w H size q hq y hy hs ε hε n
  obtain ⟨p,hp',J,_,R₀,_,ho⟩ := Tail.outer hν
  let δ := min (1/1000) ((p-1)/30)
  have hδ : δ ∈ Ioc (0:ℝ) (1/1000) :=
    ⟨lt_min (by norm_num) (div_pos (sub_pos.mpr hp'.1) (by norm_num)),min_le_left ..⟩
  have hδp : 1+30*δ ≤ p := by
    unfold δ
    linarith only [min_le_right (1/1000) ((p-1)/30)]
  have hj := tail_visit (T := T) hν hk hp hA h hw hξ hf hO hz ht hv hul ha hac hg hd hdc hl B
  have he := (tendsto_nhdsWithin_iff.mp hy).1
  obtain ⟨N⟩ := window_bound n
  obtain ⟨C,_,hC⟩ := chart_reference hν hk hc hr hp hA hsize hβ hP hu h hw hξ hf hO hz ht hv hul
    he.fst_nhds he.snd_nhds hq.2 N hδ.1 hj.exponent hj.outer
  have hF := visit hν hf hO hz ht hv hul (c := c) (f := l) ha hd hB
  filter_upwards [hs,Ioc_mem_nhdsGT (half_pos N.gap)] with r hm h₁
  have ht' := Tail.Sampling.power T hj Z hδ hδp ho he.fst_nhds he.snd_nhds hq.2 N h₁.1 h₁.2 hC
  exact ht'.tails hm hF hul he.fst_nhds he.snd_nhds hq.2 hε N h₁.1
    (h₁.2.trans_lt (half_lt_self N.gap))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Lattice
end
