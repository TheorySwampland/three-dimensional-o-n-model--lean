module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Contact.Wall
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Contact.Factor

/-! Pass finite-order estimates for the ordinary words and their
changes across every retained slot. Only the prefactor for positive
degrees pays the fixed-order inverse cost. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Contact

open Network Network.Diagram
open Network.Flow.Mark (Book)
open Magnetic.Word.Geometry (Ready Suitable)
open Finset WordJet PowerSeries
open Cut (Atom Key)
open scoped Classical

variable {κ : Type} [Fintype κ] {F : Flow.Frame κ}
    {b : Book κ} {t : F.Tone}
    {L j k : ℕ} {H K M ε δ : ℝ}


variable [DecidableEq κ] {r : Realization b t} {f g : Words t → Direction}
    (hw : (b.scheme (form t)).Bounded L H)
    (hK : 1 ≤ K) (hd : 0 ≤ δ)
    (hs : δ * Cut.Wall.feeAt κ L H K ≤ 1)
    (hi : Initial b t ε j r f K δ)
    (hv : Valid b t ε j)

def Controlled (t : F.Tone) (ε : ℝ) (j k : ℕ)
    (f : Words t → Direction) (K M : ℝ) :=
  ∀ w, Ready ε t j w → testNorm k 1 (f w) ≤ M * K^(w.card+1)

include hw hK hd hs hi hv
theorem Initial.sized {K₀ M₀ : ℝ} (hk : K ≤ K₀) (h₄ : 4 ≤ K₀)
    (hM : 1 ≤ M) (hm : M ≤ M₀) (hu : (M * Cut.Wall.feeAt κ L H K)^k * 8 ≤ M₀ * K₀)
    (hc : Controlled t ε j k f K M) :
    (code b t).Sized (fill b t f) k K₀ M₀ := by
  constructor
  · intro i z hz
    have hh := hv i z hz
    rcases z with w | ⟨a,l,x,y⟩
    · exact (hi.source w hh).trans (pow_le_pow_left₀ (zero_le_one.trans hK) hk _)
    obtain ⟨hl,he⟩ := hh
    rw [Cut.length,pow_one]
    exact ((hi.stable hw hK hd hs hl he).1.2.2 x y).trans h₄
  intro i z hz
  have hh := hv i z hz
  rcases z with w | ⟨a,l,x,y⟩
  · exact (hc w hh).trans (mul_le_mul hm (pow_le_pow_left₀ (zero_le_one.trans hK) hk _)
      (pow_nonneg (zero_le_one.trans hK) _) (zero_le_one.trans (hM.trans hm)))
  obtain ⟨hl,he⟩ := hh
  have h₁ := (hi.stable hw hK hd hs hl he).1
  rw [Cut.length,pow_one]
  exact (h₁.bound (k := k) (hw _ _ hl) hK hM (fun i j z => hc _ (he i j z)) x y).trans hu

theorem Initial.successive {K₀ η η₀ : ℝ} (hk : K ≤ K₀)
    (hM : 1 ≤ M) (he : 0 ≤ η) (het : η ≤ η₀)
    (hn : (Fintype.card κ:ℝ)^2 * ((M * Cut.Wall.feeAt κ L H K)^k * 8)^2 *
      (η * Cut.Wall.cost L H K) ≤ η₀ * K₀)
    (h' : Initial b t ε j r g K δ)
    (hf : Controlled t ε j k f K M)
    (hg : Controlled t ε j k g K M)
    (hfg : ∀ w, Ready ε t j w → testNorm k 1 (f w-g w) ≤ η*K^(w.card+1)) :
    ∀ i, ∀ z ∈ (code b t).factors i,
      testNorm k 1 (fill b t f z - fill b t g z) ≤ η₀*K₀^Cut.length z := by
  intro i z hz
  have hh := hv i z hz
  rcases z with w | ⟨a,l,x,y⟩
  · exact (hfg w hh).trans (mul_le_mul het (pow_le_pow_left₀ (zero_le_one.trans hK) hk _)
      (pow_nonneg (zero_le_one.trans hK) _) (he.trans het))
  obtain ⟨hl,hw'⟩ := hh
  have h₁ := (hi.stable hw hK hd hs hl hw').1
  have h₂ := (h'.stable hw hK hd hs hl hw').1
  rw [Cut.length,pow_one]
  exact (h₁.change (k := k) h₂ (hw _ _ hl) hK hM he
    (fun i j z => hf _ (hw' i j z)) (fun i j z => hg _ (hw' i j z))
    (fun i j z => hfg _ (hw' i j z)) x y).trans hn

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Contact
end
