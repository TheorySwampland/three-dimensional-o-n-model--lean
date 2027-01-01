module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Delivery.Height
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Delivery.Finish
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Adjust.Result

/-! Build the forest on one joint table and one physical station. All terminal reports use the same calibrated coefficients. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Adjust

open Filter Finset Real WordJet PowerSeries
open scoped Classical Topology
open Critical MeasureTheory NonGaussian Reference Recovery.Letter
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Network
open Network.Flow.Mark (Book)
open Network.Eliminate (low)
open Magnetic.Word.Geometry (Allowed Ready)
open Layout (point)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {g m L N l n₀ k j s : ℕ}
    {κ : Type} {F : Flow.Frame κ} {book : Book κ} {t : F.Tone}
    {R ρ : Spacing} {T ε ξ ζ δ D D' C₁ r η B γ : ℝ}
    {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {K : Channel (width m) (A × Tag.Bits)} {P : Sensor (A × Tag.Bits) 0 L}
    {hν : IsFreeBoundaryState betaChi ν}
    {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {U : ℤ → Expansion ℕ (A × Tag.Bits) X} {x : X}
    {hb : Baseline U s (-(j:ℤ))}
    (h : Certificate hν K P g N j book t R ρ T l hb x k r δ ζ ε C₁ D' η B)

local notation "S" => box (Survey.extentBox m j)
local notation "Y" => Entry.thin m g j
local notation "Z" => Layout.sensor m N ρ j
local notation "m₀" => fun i (z : A × Tag.Bits) => ζ * Tag.mark i z
local notation "Q" => table hb S x
local notation "G" => value hν K P g N j book t R ρ T l
local notation "F₀" => fun a => Leaf.forecast K Y m₀ U s (-(j:ℤ)) x a k r C₁ δ
local notation "f₀" => fun u => adjust (Q) K Y Z F₀ G k r δ u (point book t j u)
local notation "g₀" => fun u => G u (point book t j u)
local notation "X₀" => fun u => output (Q) K Y Z F₀ G k r δ u (point book t j u)
local notation "p₀" => Profile.sample (fun i => Survey.panel K (Entry.thin m g i) m₀) U
local notation "p₁" => Contact.probe book p₀ s j t x

variable [Fintype κ] [DecidableEq κ] [Nonempty A]
    {A₀ C₀ q τ d M V δ₀ δ₁ : ℝ} {a : Arm.Rate} {u : Setting ν book D A₀ C₀ q a}
    {Λ : FieldLaw 2} [FiniteDimensional ℝ (low Λ book.base d)]
    {e : OrthonormalBasis κ ℝ (low Λ book.base d)}

include h in
set_option maxRecDepth 4096 in
set_option maxHeartbeats 3600000 in
theorem Certificate.sheet (ha : Axis.Core hν book e R l T t A₀ C₀ τ n₀)
    (hq : (l:ℝ)^(-τ) = q) (hh : HeightBound hν ρ D) (hs : 64*ρ.val ≤ ε)
    (ht : δ*(8*D'+1) ≤ u.γ*(8*D+1))
    (hw : Thick.Weak h.context.interior P j δ₁) (hw' : δ₁ ≤ δ₀)
    (hr : Entry.Resolved ν j N n₀ δ₀) (he : 0 ≤ η) (hj : exp (-((j:ℝ)^2)) ≤ η)
    (hT : Transferable K (Layout.budget m N) j k r u.δ η (Q))
    (hI : Transferable K (Layout.budget m N) j k r u.γ η (Q))
    (hS : StableLaw K (Layout.budget m N) j k r u.γ η (Q))
    (hp : Small book t u.l j k u.H r M ε u.δ ha.realization p₁)
    (hm : 2*M ≤ V) (hv : 5 ≤ V) (hb' : 1 ≤ B) (hc : B ≤ V)
    (hξ : u.InRange V k (full u.l (Contact.form t)) η ξ) :
    ∃ z : Sheet (A × Tag.Bits) u t j k r V η ξ, z.p = p₁ := by
  obtain ⟨hd,hn⟩ := h.narrow_at hh u.height hs he ht u.tuning.narrow.2
  let z : Sheet (A × Tag.Bits) u t j k r V η ξ := {
    m := m
    N := N
    L := L
    B := l
    T := T
    R := R
    ρ := ρ
    ε := ε
    K := K
    P := P
    «Q» := Q
    hν := hν
    Λ := Λ
    d := d
    e := e
    τ := τ
    rate := hq
    n₀ := n₀
    axis := ha
    p := p₁
    smallPrice := M
    small := hp
    context := h.context
    mesh := h.mesh
    measured := h.law
    repeated := h.repeated
    δ₀ := δ₀
    weak := fun i hi H hH v hv => (hw i hi H hH v hv).trans hw'
    resolved := hr
    square := hj
    transfer := hT
    inside := hI
    stable := hS
    f := f₀
    g := g₀
    narrow := hn
    data := hd
    X := X₀
    actual := fun v _ hy => output_eq (Q) K Y Z F₀ G v hy
    closed := h.seal_at hp hm hv hb' hc he
    errors := hξ
  }
  exact ⟨z,rfl⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Adjust
end
