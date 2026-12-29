module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Restart.Omit.Initial
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Iterate

/-! The same signed permutation acts before and after each
conditional update. Working on the full odd cube also covers kernels
whose actual support omits some offsets. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Symmetry

open Reference Meet MeasureTheory Filter Stress Critical
open Meet.Restart.Tagged
open Recovery.Letter.Restart.Symmetry
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open scoped Classical Topology

variable {A : Type} [Fintype A] {m : ℕ} {K : Channel (width m) A}
    {φ : Group3 →* Equiv.Perm A} {U : Reader A}

open Stress.Fixed.Construction.Mesh.Root (embed)
open QFTInfra.Foundation

theorem commute (g : Group3) (ω : Field 2) (i : Site) :
    Omit.transform g (ω.comp (Reference.translate (site g.1 i))) =
      (Omit.transform g ω).comp (Reference.translate i) := by
  apply ContinuousLinearMap.ext
  intro f
  apply congrArg ω
  apply SchwartzMap.ext
  intro x
  change spin g.2 (f ((point_linear g.1).symm (x - embed (site g.1 i)))) =
    spin g.2 (f ((point_linear g.1).symm x - embed i))
  rw [embed_site,← point_linear_apply,map_sub,LinearIsometryEquiv.symm_apply_apply]

theorem dilate (Δ : ℝ) (m : ℕ) (g : Group3) (ω : Field 2) :
    Sensor.D Δ m (Omit.transform g ω) = Omit.transform g (Sensor.D Δ m ω) := by
  apply ContinuousLinearMap.ext
  intro f
  apply congrArg (fun v => ((width m:ℝ)^3 / (width m:ℝ)^Δ) • ω v)
  apply SchwartzMap.ext
  intro x
  change spin g.2 (f ((width m:ℝ) • (point_linear g.1).symm x)) =
    spin g.2 (f ((point_linear g.1).symm ((width m:ℝ) • x)))
  rw [map_smul (point_linear g.1).symm (width m:ℝ) x]

def Covariant (φ : Group3 →* Equiv.Perm A) (U : Reader A) : Prop :=
  ∀ g ω i a, (U.sensor.read (Omit.transform g ω) i).mass ((φ g).symm a) =
    (U.sensor.read ω (site g.1 i)).mass a

def Compatible (φ : Group3 →* Equiv.Perm A) (K : Channel (width m) A) : Prop :=
  ∀ g x i a, (K.rule (K.input (Restart.Layer.relabel (site g.1) (φ g) x) i)).mass
    ((φ g).symm a) = (K.rule (K.input x (site g.1 i))).mass a

theorem Compatible.rule (hc : Mixing.Interior K) (hk : Compatible φ K)
    (g : Group3) (i : Site) (w : ↥(box m) → A) (a : A) :
    (Terminal.rule hc i ((φ g).symm ∘ w ∘ digit g.1 m)).mass ((φ g).symm a) =
      (Terminal.rule hc (site g.1 i) w).mass a := by
  let x (j : Site) := if h : j ∈ box m then w ⟨j,h⟩ else a
  have hx (d : ↥(box m)) : x d.val = w d := dite_eq_left d.property
  have hl : K.input (Restart.Layer.relabel (site g.1) (φ g) x) 0 =
      ((φ g).symm ∘ w ∘ digit g.1 m) ∘ Terminal.cell hc := by
    funext d
    change (φ g).symm (x (site g.1 (width m • (0:Site) + d.val))) = _
    rw [smul_zero,zero_add]
    exact congrArg (φ g).symm (hx (digit g.1 m (Terminal.cell hc d)))
  have hr : K.input x (site g.1 0) = w ∘ Terminal.cell hc := by
    funext d
    change x (width m • site g.1 0 + d.val) = _
    rw [Omit.site_zero,smul_zero,zero_add]
    exact hx (Terminal.cell hc d)
  have hh := hk g x 0 a
  rw [hl,hr] at hh
  exact hh

open Recovery.Layer.Band

theorem update (hc : Mixing.Interior K) (hk : Compatible φ K)
    (Δ : ℝ) (ω : Field 2)
    (hu : ∀ g i a,
      (U.sensor.read (Omit.transform g (Sensor.D Δ m ω)) i).mass ((φ g).symm a) =
        (U.sensor.read (Sensor.D Δ m ω) (site g.1 i)).mass a) (g : Group3) (i : Site) (a : A) :
    ((Sensor.step Δ K U).sensor.read (Omit.transform g ω) i).mass ((φ g).symm a) =
      ((Sensor.step Δ K U).sensor.read ω (site g.1 i)).mass a := by
  rw [← push hc,← push hc,dilate]
  let E := (digit g.1 m).symm.arrowCongr (φ g).symm
  simp only [Tree.push,UniqueCFT.Report.Law.bind_mass,UniqueCFT.Report.Law.mean]
  symm
  refine Fintype.sum_equiv E _ _ fun w => ?_
  refine congrArg₂ (· * ·) ?_ (hk.rule hc g i w a).symm
  symm
  refine Fintype.prod_equiv (digit g.1 m) _ _ fun d => ?_
  have he : site g.1 (Tree.child m i d) = Tree.child m (site g.1 i) (digit g.1 m d) := by
    rw [Tree.child,site_add,Omit.site_mul]
    rfl
  exact (hu g (Tree.child m i d) (w (digit g.1 m d))).trans
    (congrArg (fun b => (U.sensor.read (Sensor.D Δ m ω) b).mass (w (digit g.1 m d))) he)

theorem Covariant.step (hc : Mixing.Interior K) (hk : Compatible φ K)
    (hu : Covariant φ U) (Δ : ℝ) : Covariant φ (Sensor.step Δ K U) :=
  fun g ω => update hc hk Δ ω (fun h => hu h _) g

theorem Covariant.iterate (hc : Mixing.Interior K) (hk : Compatible φ K)
    (hu : Covariant φ U) (Δ : ℝ) (n : ℕ) :
    Covariant φ ((Sensor.step Δ K)^[n] U) := by
  induction n with
  | zero => exact hu
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact ih.step hc hk Δ

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Symmetry
end
