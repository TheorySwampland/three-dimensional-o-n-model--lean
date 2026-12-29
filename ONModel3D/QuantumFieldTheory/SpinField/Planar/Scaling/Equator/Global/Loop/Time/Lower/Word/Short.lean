module

public import UniqueCFT.Entropy.WordMerge
import Mathlib.Tactic.Linarith

/-! # Three extended cuts of one balanced period

Both the period and its opposite end at the endpoint of a single
flat stroke. This lets each extended cut be read in two contexts
using only two flat cap values.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Word

open UniqueCFT.Entropy.PulseWord UniqueCFT.Entropy.PulseWord.Path

def first : Path := pulses period

def second : Path := pulses [false,true,true,false]

variable {d : Path → Path → ℝ} {I : Path → ℝ} {E : ℝ}

private theorem pair {p q : Path} (hd : MergeLaw d) (hl : Local (net d I))
    (hf : I [.flat] = 0) (hf₂ : I [.flat,.flat] = 0)
    (hp : endpoint p = endpoint [.flat]) (hq : endpoint q = endpoint [.flat])
    (hi : |I p| ≤ E) (hj : |I q| ≤ E) (hm : |I (p ++ q)| ≤ E) :
    d p q ≤ d [.flat] [.flat] + 3*E := by
  have sp : Straight p := ⟨4,hp⟩
  have sq : Straight q := ⟨4,hq⟩
  have sf : Straight [.flat] := ⟨4,rfl⟩
  have h₁ := hl hp [] q [] [] (by simpa using sp.append sq) (by simpa using sp)
  have h₂ := hl hq [.flat] [] [] [] (by simpa using sf.append sq) (by simpa using sq)
  have ht : I ([.flat] ++ [.flat]) = 0 := hf₂
  simp only [List.nil_append,List.append_nil,net,hd.cost_append,ht,hf] at h₁ h₂
  linarith only [h₁,h₂,(abs_le.mp hi).1,(abs_le.mp hj).1,(abs_le.mp hm).2]

theorem short (hd : MergeLaw d) (hl : Local (net d I)) (hf : I [.flat] = 0)
    (hf₂ : I [.flat,.flat] = 0)
    (hm : ∀ u p q v : Path, d p q ≤ d (u ++ p) (q ++ v))
    (hE : ∀ p ∈ ({first,second} : Set Path), |I p| ≤ E)
    (h₂ : ∀ p ∈ ({first,second} : Set Path), ∀ q ∈ ({first,second} : Set Path),
      |I (p ++ q)| ≤ E) :
    net d I (pulses period) ≤ 3 * d [.flat] [.flat] + 10*E := by
  have hp : endpoint first = endpoint [.flat] := endpoint_period
  have hq : endpoint second = endpoint [.flat] := by decide
  have ha : first ∈ ({first,second} : Set Path) := .inl rfl
  have hb : second ∈ ({first,second} : Set Path) := .inr rfl
  have bound {p q : Path} (hpq : endpoint p = endpoint [.flat])
      (hqp : endpoint q = endpoint [.flat]) (h₁ : p ∈ ({first,second} : Set Path))
      (h₃ : q ∈ ({first,second} : Set Path)) :=
    pair hd hl hf hf₂ hpq hqp (hE p h₁) (hE q h₃) (h₂ p h₁ q h₃)
  have hx : d (pulses [true]) (pulses [false]) ≤ d first second :=
    hm (pulses [true,false,false]) (pulses [true]) (pulses [false]) (pulses [true,true,false])
  have hy : d (pulses [false]) (pulses [true]) ≤ d second first :=
    hm (pulses [false,true,true]) (pulses [false]) (pulses [true]) (pulses [false,false,true])
  have hz : d (pulses [true,false]) (pulses [false,true]) ≤ d second second :=
    hm (pulses [false,true]) (pulses [true,false]) (pulses [false,true]) (pulses [true,false])
  have hc := hd.cost_append (pulses [true,false]) (pulses [false,true])
  change cost d (pulses period) =
    cost d [.pulse false] + d (pulses [true]) (pulses [false]) +
    (cost d [.pulse true] + d (pulses [false]) (pulses [true])) +
      d (pulses [true,false]) (pulses [false,true]) at hc
  rw [hd.cost_singleton,hd.cost_singleton] at hc
  rw [net,hc]
  change _ - I first ≤ _
  linarith only [hx.trans (bound hp hq ha hb), hy.trans (bound hq hp hb ha),
    hz.trans (bound hq hq hb hb), (abs_le.mp (hE _ ha)).1]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Word
end
