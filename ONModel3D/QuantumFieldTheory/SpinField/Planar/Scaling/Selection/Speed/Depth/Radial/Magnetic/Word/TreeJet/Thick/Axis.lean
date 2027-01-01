module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Thick.One
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Thick.Zero
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Layout.Satellite
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Layout.Replace

/-! At every leg the same conditional constant controls the measured Taylor coefficient and both translated magnetic wall tests. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Thick

open Critical MeasureTheory NonGaussian StatisticalMechanics
open Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Mesh.Root
open Stress.Fixed.Gap.Report (Test)
open Reference Recovery.Letter
open Recovery.Layer.Band (domain)
open Finset
open scoped Classical

local notation "Ω" => SpinConfiguration 2
variable {ν : ProbabilityMeasure Ω} {I : Type} {Y : I → Observable}
    {G : Observable} {C D : ℝ}

open Block (width center region)
open Survey (span thickness district hub blocks)
open StatisticalMechanics (move)
open Layout (Room central diameter bias)
open Recovery.Layer.Band.Tree (combine)
variable {m j g H L N : ℕ} {a : Signal.Mark} {ρ : Spacing} {y : Site}
local notation "H₀" => thickness 4 j
local notation "Z" => center 0 L (Prod.fst a)
local notation "B" => span m g H₀ a L

open Meet.Mixing (mean)
open Chain.Scale.Report.Gain.Carrier (reader)
open Recovery.Layer.Band.Tree (iterate)
open Recovery.Letter.Restart (Repeated)
open Meet.Terminal (rule)
open Real Reference
open Survey (Index)
variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {K : Channel (width m) (A × Tag.Bits)} {P : Sensor (A × Tag.Bits) 0 L}
    {hν : IsFreeBoundaryState betaChi ν}
    {δ c : ℝ} {q : Spacing} {k n₀ r : ℕ} {S : Finset Site}
local notation "thin" => Survey.shell m g H₀
local notation "thick" => Layout.sensor m N ρ j

open Network
open Network.Flow.Mark (Book)
open Magnetic.Word.Geometry (Allowed Ready Accurate scene unit site)
open Contact (Words marks)
open Target (atom)
open Layout (point siteAt)
open PowerSeries
variable {κ : Type} {F : Flow.Frame κ} {b : Book κ}
    {t : F.Tone} {R : Spacing} {l : ℕ} {T : ℝ} {w : Words t} {ε ξ ζ : ℝ}
    {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {U : ℤ → Expansion ℕ (A × Tag.Bits) X} {s : ℕ} {n : ℤ}
local notation "M" => marks b t j w
local notation "m₀" => fun i (x : A × Tag.Bits) => ζ * Tag.mark i x


theorem at_origin (hν : IsFreeBoundaryState betaChi ν) (i : Index M)
    (hw : Ready ε t j w) (R : Spacing) (T : ℝ) (l : ℕ) :
    let u := atom w i
    origin hν (Short.mesh R b.unit T l (scene t) u) (((M).get i).2.2) =
      Short.field hν R b.unit T l (scene t) u ∘
      StatisticalMechanics.shift (-(site R T l (scene t) u)) := by
  intro u
  funext σ
  rw [Function.comp_apply,Short.field_apply,Layout.located hw,point,
    Short.mark_eq _ _ _ _ (hw.safe.allowed _ (Target.atom_mem i))]
  simp only [origin,Pi.smul_apply,smul_eq_mul,Magnet.spinAt,StatisticalMechanics.shift,
    neg_add_cancel]
  rfl

set_option maxHeartbeats 1300000 in
theorem axis (hK : Meet.Mixing.Interior K) (hr : Repeated L P.read)
    (hb : Baseline U s n) (hu : Consistent U s n)
    (he : ∀ S, Profile.base ∘ Profile.test U s n (S := S) = mean ((reader P).draw ν) S)
    (x : X) (hQ : ∀ z, (table hb S x).base z = entries ((reader P).draw ν) S z)
    (hap : Aperture ν δ k n₀ j) (hweak : Weak hK P j δ)
    (hp : Contact.Parcel m g 0 j K M) (ht : Price hν K P g j M D c)
    (hk : k ≤ N) (hg : 128 ≤ g * ρ.val) (hζ : 0 < ζ)
    (h : Layout.Schedule m N R ρ b t j) (hw : Ready ε t j w)
    (hF : F.ratio.val = (l:ℝ)) (hL : (spacing T).val * width L = (Signal.step F j).val)
    (hτ : b.unit.val ≤ 1) (i : Index M)
    (hc : Accurate R T ξ l (scene t) (atom w i))
    (hd : ξ * unit l (scene t) (atom w i) ≤ (Signal.step F j).val)
    (hs : Entry.support K (thin ((M).get i)) ⊆ S)
    (ht' : Entry.support K (thick ((M).get i)) ⊆ S) :
    let a := (M).get i
    let u := atom w i
    let V := Entry.sample K (thin a) hs
    let W := Entry.sample K (thick a) ht'
    let G := field hν m g j L a (Short.mesh R b.unit T l (scene t) u) (siteAt R T l t u)
    let f := forecast ν (W.obs P) G
    let v := coeff 0 ∘ Leaf.raw K thin m₀ U s n x a
    let e := D * exp (-c*j)
    let F₀ := W.value P f ∘ StatisticalMechanics.shift (-(siteAt R T l t u)) -
      Short.field hν R b.unit T l (scene t) u ∘ StatisticalMechanics.shift (-(site R T l (scene t) u))
    let r := Wall.radius ρ T (Short.size b.unit F.ratio.val (scene t) u)
    let Q := table hb S x
    Test G D ∧ (∀ z, |f z| ≤ D) ∧
      (∑ z, Q.charge W z * |Q.average W V v z - f z|) ≤ e ∧
      wallReading ν F₀ r ≤ e ∧ wallReading (freeCube r) F₀ r ≤ e ∧
      DependsOn G (StatisticalMechanics.move (center 0 L a.1) (box (span m g H₀ a L)) : Set Site) ∧
      4 * span m g H₀ a L ≤ r ∧
      WallGate.Door.predict r (G ∘ StatisticalMechanics.shift (-(siteAt R T l t u))) =
        WallGate.Door.predict r (Short.field hν R b.unit T l (scene t) u ∘
          StatisticalMechanics.shift (-(site R T l (scene t) u))) := by
  have hv := hw.safe.allowed _ (Target.atom_mem i)
  have hy := Layout.satellite hF hL hv hc hd ρ b
  have hx := Layout.located hw i
  have ha := h.original _ hv
  have hf := Target.ratio_error hτ hc hd hL
  rw [← hF] at hf
  rw [← Layout.point_size _ _ hv] at hf
  have hl := h.indexed hw i
  have hz := (hp.gaps.2.2.2 i).1
  rw [hx] at hz
  have hh := Layout.radius_fit (h.leg _ hv).room hg (le_trans (by decide) hap.large) hz hv hL
  rw [← hx] at hy ha hf hh
  have e' := one hK hr (table hb S x) hQ hap hweak hp ht hk hg i hl ha hf hy hh hs ht'
  dsimp only at e' ⊢
  rw [at_origin hν i hw R T l] at e'
  rw [constant hu he hν hK hr hζ i hs x]
  exact e'

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Thick
end
