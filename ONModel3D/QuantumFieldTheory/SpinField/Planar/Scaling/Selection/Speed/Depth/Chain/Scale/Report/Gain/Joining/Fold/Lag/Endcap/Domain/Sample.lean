module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Endcap.Domain.Source
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Endcap.Domain.Height
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Epoch.Physical.Sample

/-! The original physical sample and the enlarged box use identical sensors and the same shifted table. All radii below the available depth can be read from these sensors. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Endcap.Domain

open Critical Filter MeasureTheory NonGaussian Reference WordJet Network
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Recovery.Letter
open Recovery.Letter.Restart (Repeated)
open Recovery.Letter.Restart.Symmetry (Group3)
open Recovery.Layer.Band.Tree (combine one)
open Network.Eliminate (low)
open Network.Flow.Mark (Book)
open TreeJet (Baseline Measured table)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {Q : FieldLaw 2}
    {κ A X : Type} [Fintype κ] [Fintype A] [MeasurableSpace A]
    [MeasurableSingletonClass A] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {m D : ℕ} {d : ℝ} {K : Channel (width m) (A × Tag.Bits)}
    {U : ℤ → Expansion ℕ (A × Tag.Bits) X}

structure Sample (hν : IsFreeBoundaryState betaChi ν)
    (b : Book κ) [FiniteDimensional ℝ (low Q b.base d)]
    (e : OrthonormalBasis κ ℝ (low Q b.base d)) (R : Spacing) (B : ℕ)
    (A₀ C b₀ : ℝ) (n₀ L₀ : ℕ) (ψ : RealTest) (g : Tag.Gain) (ξ τ : ℝ)
    (hc : Meet.Mixing.Interior K) (β : Group3 →* Equiv.Perm (A × Tag.Bits))
    (q : ℕ → ℤ → Letters (A × Tag.Bits)) (θ η : ℝ)
    (hbase : ∀ i t, Baseline U i t) (z : ℕ × ℕ) (j : ℕ)
    (V : Sensor (A × Tag.Bits) 0 D) (W : Sensor (A × Tag.Bits) 0 (combine m D)) : Prop where
  ordinary : Relay.Epoch.Physical.Sample hν b e R B A₀ C b₀ n₀ L₀ ψ g ξ τ hc β q θ η hbase z V W
  cover : (width m:ℝ)^j ≤ R.val*width D
  height : ∀ r : Spacing, 1 ≤ r.val → ∀ i : ℕ, (B:ℝ)^i*r.val ≤ (width m:ℝ)^j →
    let t := Relay.Layout.wall D B R r i
    n₀ ≤ t ∧ Height.Effective e ν A₀ C b₀ B t
      (Short.inner hν R b.unit b.base b.left t) (Short.outer hν R b.unit b.base b.right t)
  first : Relay.Restore.Passive hc V j θ
  second : Relay.Restore.Passive hc V j η
  measured (S : Finset Site) (x : X) :
    Measured V ν (table (U := U) (hbase z.1 (-(z.2:ℤ))) S x)

open Meet.Weight (actual)
open Meet.Mixing (mean)
open TreeJet (late late_stage)

variable {L s n₀ B : ℕ} {A₀ C b₀ ξ τ θ η : ℝ}
    {hν : IsFreeBoundaryState betaChi ν} {b : Book κ} [FiniteDimensional ℝ (low Q b.base d)]
    {e : OrthonormalBasis κ ℝ (low Q b.base d)} {R : Spacing}
    {ψ : RealTest} {g : Tag.Gain} {hc : Meet.Mixing.Interior K}
    {β : Group3 →* Equiv.Perm (A × Tag.Bits)} {q : ℕ → ℤ → Letters (A × Tag.Bits)}
    {l : Filter ℕ} {w J : ℕ → ℝ}

theorem sample (hs : Sensors ν ψ g ξ τ hc β q l (actual w J) L s θ η)
    (hw : Meet.PositiveScale l w) (hc₀ : Depth.Common l w J) (hl : l ≤ atTop)
    (hm : 1 < width m)
    (hh : ∀ᶠ n in l, ∀ j ≤ actual w J n, ∀ r : Spacing, 1 ≤ r.val → ∀ i : ℕ,
      (B:ℝ)^i*r.val ≤ (width m:ℝ)^(actual w J n) →
      let t := Relay.Layout.wall (Relay.Epoch.depth m L s n j) B R r i
      n₀ ≤ t ∧ Height.Effective e ν A₀ C b₀ B t
        (Short.inner hν R b.unit b.base b.left t) (Short.outer hν R b.unit b.base b.right t))
    (hbase : ∀ i t, Baseline U i t)
    (hq : ∀ i t S, Profile.base ∘ Profile.test U i t (S := S) = mean (q i t) S)
    (L₀ : ℕ) :
    ∀ᶠ z : ℕ × ℕ in late l (actual w J),
      let D := Relay.Epoch.depth m L s z.1 z.2
      ∃ V : Sensor (A × Tag.Bits) 0 D, ∃ W : Sensor (A × Tag.Bits) 0 (combine m D),
        Sample hν b e R B A₀ C b₀ n₀ L₀ ψ g ξ τ hc β q θ η hbase z (actual w J z.1) V W := by
  have hj : ∀ᶠ z : ℕ × ℕ in late l (actual w J), z.2 ≤ actual w J z.1 := by
    rw [late,eventually_inf_principal]
    exact .of_forall fun _ h => h
  filter_upwards [hs L₀,hj,late_stage.eventually hh,
    late_stage.eventually (cover hw hc₀ hl hm R L s)] with z hz ht he hr
  obtain ⟨hL,V,W,ha,hV,hW,h₁,h₂⟩ := hz
  have hq' (S : Finset Site) (x : X) : Measured V ν (table (hbase z.1 (-(z.2:ℤ))) S x) :=
    Expense.table_measured (U := U) (Y := V) (hbase z.1 (-(z.2:ℤ))) x (hq z.1 _ _) hV.draw
  have hb := pow_le_pow_right₀ (Nat.one_le_cast.mpr hm.le : (1:ℝ) ≤ width m) ht
  exact ⟨V,W,⟨hL,hb.trans (hr _ ht),fun r h i hi => he _ ht r h i (hi.trans hb),
    ha,hV,hW,fun n hn => h₁ n (hn.trans ht),fun n hn => h₂ n (hn.trans ht),hq' _,hV.repeated⟩,
    hr _ ht,he _ ht,h₁,h₂,hq'⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Endcap.Domain
end
