module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Law.Limit.Channel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Law.Limit.Vector
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Law.Limit.WeightedPairing

/-! The complete finite report table, its velocities and the two
external probes form one finite-dimensional vector. They are always
evaluated on one sample of the same field. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Law

open Critical Scaling Scaling.Collision Scaling.FirstZero MeasureTheory Filter
open scoped Topology InnerProductSpace
open QFTInfra.Foundation Fixed.Construction Fixed.Construction.Mesh
open Fixed.Construction.Response.Root (Weight)
open Fixed.Construction.Posterior
open NonGaussian
open Critical.Interaction (Kernel)
open QFTInfra.WightmanAxiom (JointDistribution)
open Fixed StatisticalMechanics.PhaseDiagram

namespace Limit

open QFTInfra.Lattice.MaximalCorrelation renaming translate → shiftSpin

abbrev Key (I : Type) := (I × Option Axis × Fin 2) ⊕ Fin 2
abbrev Data (I : Type) := Key I → ℝ

variable {I : Type}

def color : Key I → Fin 2
  | .inl p => p.2.2
  | .inr _ => 0

def signalIndex (p : I × Fin 2) : Key I := .inl (p.1,none,p.2)
def velocityIndex (i : I) (b : Axis) (j : Fin 2) : Key I := .inl (i,some b,j)
def signal (p : I × Fin 2) (x : Data I) := x (signalIndex p)
def velocity (i : I) (b : Axis) (j : Fin 2) (x : Data I) := x (velocityIndex i b j)
def outside (x : Data I) := x (.inr 0) * x (.inr 1)

def channel {Ω : Type} (S : I × Fin 2 → Ω → ℝ) (V : I → Axis → Fin 2 → Ω → ℝ)
    (L R : Ω → ℝ) (ω : Ω) : Data I
  | .inl (i,none,j) => S (i,j) ω
  | .inl (i,some b,j) => V i b j ω
  | .inr i => ![L,R] i ω

def spin (T : Grid.Table I) (z : Spacing → Spacing) (e : Spacing)
    (u : Response.Test) (v : Site) (σ : SpinConfiguration 2) : Data I :=
  channel (fun k => T.signal k ∘ shiftSpin v)
    (fun i b j => T.velocity i b j ∘ shiftSpin v)
    (Response.Cell.signal z e u.left) (Response.Cell.signal z e u.right) σ

def field (T : Table I) (u : Response.Test) (ω : Field 2) : Data I :=
  channel T.S T.V (fun η => η (componentTest 0 u.left))
    (fun η => η (componentTest 0 u.right)) ω

theorem outside_spin (T : Grid.Table I) (z : Spacing → Spacing) (e : Spacing)
    (u : Response.Test) (v : Site) (σ : SpinConfiguration 2) :
    outside (spin T z e u v σ) = Response.Cell.product z e u σ := rfl

theorem outside_field (T : Table I) (u : Response.Test) (ω : Field 2) :
    outside (field T u ω) = ω (componentTest 0 u.left) * ω (componentTest 0 u.right) := rfl

theorem probe_motion {f : RealTest} (hf : HasCompactSupport ⇑f) {r : ℕ → ℝ}
    (hr : Tendsto r atTop (𝓝 0)) :
    Motion (fun j => Response.Cell.probe f hf (r j)) f := by
  have he (t : ℝ) : averageTest f hf 1 t 0 = Response.Cell.probe f hf t := by
    ext y
    rw [averageTest_apply,Response.Cell.probe_apply,one_mul,sub_zero]
  have he' : Response.Cell.probe f hf 0 = f := by
    ext y
    rw [Response.Cell.probe_apply,Response.Cell.average_zero]
  have h := averageTest_motion hf (tendsto_const_nhds (x := (1:ℝ))) hr
    (tendsto_const_nhds (x := (0 : Point 2)))
  simpa only [he,he'] using h

variable (W : Grid.Window) (H : Grid.Marks) (k : ℕ) (hk : 1 ≤ (k:ℝ))
    (M Δ : ℝ) (a : Spacing) (t : Grid.Net.Public H) (u : Response.Test)

def tests (c : ℝ) (x : Point 2) : Key (Grid.Net.Index k M) → RealTest
  | .inl (i,b,_) => Sensor.sample (window W c) k hk t.2.1 (H.height t.2.2 i) b Δ a
      (Sensor.position k a x t.2.1 i)
  | .inr j => ![u.left,u.right] j

def cellTests (ν : Grid.Law) (z : Spacing → Spacing) (n : ℕ) (v : Site) :
    Key (Grid.Net.Index k M) → RealTest
  | .inl (i,b,_) => sensorTest W k hk t.2.1 (H.height t.2.2 i) b a ν z n
      (Grid.Net.center k n t.1 t.2.1 i + Grid.embed v)
  | .inr j => ![Response.Cell.probe u.left u.compact_left (spacing a n).val,
      Response.Cell.probe u.right u.compact_right (spacing a n).val] j

theorem tests_eq (c : ℝ) (x : Point 2) :
    vector color (tests W H k hk M Δ a t u c x) =
      field (Sensor.table (window W c) H k hk M Δ a x t) u := by
  funext ω y
  rcases y with ⟨i,_ | b,j⟩ | j
  · rfl
  · rfl
  · fin_cases j <;> rfl

variable {ν : Grid.Law} {S : LatticeFamily} {z : Spacing → Spacing}
    {μ : FieldLaw 2} {Δ M} {m : ℕ → ℕ}

theorem cellTests_eq (hS : IsRawField S) (hl : 4 ≤ (k:ℝ)) (hM : 1 ≤ M)
    {n : ℕ} (hn : 4 ≤ (n:ℝ)) (v : Site) (σ : SpinConfiguration 2) :
    vector color (cellTests W H k hk M a t u ν z n v)
      ((z (spacing a n)).val • S (spacing a n) σ) =
      spin (Grid.Net.table W ν H k n M t) z (spacing a n) u v σ := by
  have hn' : 0 < n := by exact_mod_cast (show (0:ℝ) < n by linarith)
  have he (i : Grid.Net.Index k M) (b : Option Axis) (j : Fin 2) :=
    channel_raw W k hk t.2.1 (H.height t.2.2 i) b a hS ν z hn'
      (Grid.Net.center k n t.1 t.2.1 i) v j
      (fun y => Grid.Net.weight_mem W ν hl hn hM t.1 t.2.1 i _ b (v := y)) σ
  funext y
  rcases y with ⟨i,_ | b,j⟩ | j
  · exact (he i none j).symm
  · exact (he i (some b) j).symm
  · fin_cases j
    · exact (Response.Cell.signal_raw hS z _ _ u.compact_left σ).symm
    · exact (Response.Cell.signal_raw hS z _ _ u.compact_right σ).symm

theorem tests_motion {c : ℝ} (hc : Unit ν z Δ c m) {v : ℕ → Site} {x : Point 2}
    (hv : Tendsto (fun j => position (spacing a (m j)) (v j)) atTop (𝓝 x))
    (y : Key (Grid.Net.Index k M)) :
    Motion (fun j => cellTests W H k hk M a t u ν z (m j) (v j) y)
      (tests W H k hk M Δ a t u c x y) := by
  have hf := (spacing_vanishing a).comp hc.indices.tendsto_atTop
  rcases y with ⟨i,b,j⟩ | j
  · apply sensor_motion W k hk t.2.1 (H.height t.2.2 i) b a hc
    have ho := hf.smul_const (Root.offset t.1)
    rw [zero_smul] at ho
    have hz := hv.add (ho.add (tendsto_const_nhds
      (x := a.val • Grid.turn t.2.1 (Grid.Net.relative k i))))
    rw [zero_add] at hz
    refine hz.congr' ?_
    filter_upwards [hc.indices.tendsto_atTop.eventually (eventually_gt_atTop 0)] with j hj
    dsimp only [Function.comp_apply,Grid.Net.center]
    rw [show position (spacing a (m j)) (v j) =
      (spacing a (m j)).val • Grid.embed (v j) by rfl]
    rw [smul_add,smul_add,smul_smul,spacing_val a hj,div_mul_cancel₀ _ (by positivity),
      add_comm _ ((a.val / m j) • Grid.embed (v j))]
  · fin_cases j
    · exact probe_motion u.compact_left hf
    · exact probe_motion u.compact_right hf

variable [Fintype I]

/-- A single sequence of laws carries every signal, velocity and
external leg. This also keeps the two cutoff comparisons coupled. -/
structure Recording (ν : Grid.Law) (μ : FieldLaw 2)
    (X : ℕ → SpinConfiguration 2 → Data I) (Y : Field 2 → Data I) : Prop where
  exists_laws : ∃ (p : ℕ → ProbabilityMeasure (Data I)) (q : ProbabilityMeasure (Data I)),
    Joint p q ∧ MeasurePreserving Y μ.toMeasure q.toMeasure ∧
    ∀ᶠ j in atTop, MeasurePreserving (X j) ν.toMeasure (p j).toMeasure

theorem recording (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : HasFieldLimit atBot (law ν S z) μ)
    {c : ℝ} (hc : Unit ν z Δ c m) (hl : 4 ≤ (k:ℝ)) (hM : 1 ≤ M)
    {v : ℕ → Site} {x : Point 2}
    (hv : Tendsto (fun j => position (spacing a (m j)) (v j)) atTop (𝓝 x)) :
    Recording ν μ
      (fun j => spin (Grid.Net.table W ν H k (m j) M t) z (spacing a (m j)) u (v j))
      (field (Sensor.table (window W c) H k hk M Δ a x t) u) := by
  let b j := spacing a (m j)
  have hb : Tendsto b atTop atBot := (Ratio.tendsto_atBot_of_vanishing
    (spacing_vanishing a)).comp hc.indices.tendsto_atTop
  have hh : HasFieldLimit atTop (fun j => law ν S z (b j)) μ :=
    ⟨h.1.comp hb,fun n f => ⟨(h.2 n f).1,fun _ => (h.2 n f).2.1 _,
      (h.2 n f).2.2.comp hb⟩⟩
  have ht := joint (fun j => law_regular hν hS z (b j)) hh color
    (g := fun j => cellTests W H k hk M a t u ν z (m j) (v j))
    (f := tests W H k hk M Δ a t u c x) (tests_motion W H k hk a t u hc hv)
  refine ⟨_,_,ht,?_,?_⟩
  · rw [← tests_eq]
    exact project_preserving _ _ _
  filter_upwards [hc.indices.tendsto_atTop.eventually (eventually_ge_atTop 4)] with j hj
  have he := project_preserving (law ν S z (b j)) color
    (cellTests W H k hk M a t u ν z (m j) (v j))
  have hs : MeasurePreserving (fun σ => (z (b j)).val • S (b j) σ)
      ν.toMeasure (law ν S z (b j)).toMeasure := ⟨(lattice_scaled hS z _).1,rfl⟩
  have hd := he.comp hs
  rw [show vector color (cellTests W H k hk M a t u ν z (m j) (v j)) ∘
      (fun σ => (z (b j)).val • S (b j) σ) =
      spin (Grid.Net.table W ν H k (m j) M t) z (spacing a (m j)) u (v j) from
    funext (cellTests_eq W H k hk a t u hS hl hM (by exact_mod_cast hj) (v j))] at hd
  exact hd

end Limit

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Law
end
